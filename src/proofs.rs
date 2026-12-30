//! Proof-carrying verified artifacts and guard elision statistics.
use super::*;
pub(crate) use crate::outcome::ElisionMode;
use crate::outcome::{Diagnostic, ElisionReport, Kind};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum ProofKind {
    BoundsRead,
    BoundsWrite,
    NonZeroDivisor,
    SliceRange,
    AssertTrue,
    ShortAdd,
    ShortSub,
    ShortMul,
    ShortDiv,
    ShortRem,
    ShortNeg,
    ShortCmp,
}

impl ProofKind {
    pub(crate) const ALL: [ProofKind; 12] = [
        Self::BoundsRead,
        Self::BoundsWrite,
        Self::NonZeroDivisor,
        Self::SliceRange,
        Self::AssertTrue,
        Self::ShortAdd,
        Self::ShortSub,
        Self::ShortMul,
        Self::ShortDiv,
        Self::ShortRem,
        Self::ShortNeg,
        Self::ShortCmp,
    ];

    pub(crate) fn as_str(self) -> &'static str {
        match self {
            Self::BoundsRead => "BoundsRead",
            Self::BoundsWrite => "BoundsWrite",
            Self::NonZeroDivisor => "NonZeroDivisor",
            Self::SliceRange => "SliceRange",
            Self::AssertTrue => "AssertTrue",
            Self::ShortAdd => "ShortAdd",
            Self::ShortSub => "ShortSub",
            Self::ShortMul => "ShortMul",
            Self::ShortDiv => "ShortDiv",
            Self::ShortRem => "ShortRem",
            Self::ShortNeg => "ShortNeg",
            Self::ShortCmp => "ShortCmp",
        }
    }

    pub(crate) fn parse(text: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|kind| kind.as_str() == text)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct ProofEntry {
    pub(crate) symbol: String,
    pub(crate) node_id: u64,
    pub(crate) kind: ProofKind,
    pub(crate) snapshot_sha256: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ProvenObligation {
    pub(crate) symbol: String,
    pub(crate) node_id: u64,
    pub(crate) kind: ProofKind,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct ProofSet {
    snapshot_sha256: String,
    entries: Vec<ProofEntry>,
}

fn proof_error(message: impl Into<String>) -> Diagnostic {
    Diagnostic::new(
        Kind::Internal,
        format!("invalid proofs section: {}", message.into()),
    )
}

impl ProofSet {
    #[cfg(test)]
    pub(crate) fn empty(snapshot_sha256: String) -> Self {
        Self {
            snapshot_sha256,
            entries: Vec::new(),
        }
    }

    pub(crate) fn new(
        snapshot_sha256: String,
        obligations: impl IntoIterator<Item = ProvenObligation>,
    ) -> Self {
        let mut entries: Vec<ProofEntry> = obligations
            .into_iter()
            .map(|obligation| ProofEntry {
                symbol: obligation.symbol,
                node_id: obligation.node_id,
                kind: obligation.kind,
                snapshot_sha256: snapshot_sha256.clone(),
            })
            .collect();
        entries.sort();
        entries.dedup();
        Self {
            snapshot_sha256,
            entries,
        }
    }

    pub(crate) fn from_decoded(snapshot_sha256: String, entries: Vec<ProofEntry>) -> R<Self> {
        let mut previous: Option<(&str, u64, ProofKind)> = None;
        for entry in &entries {
            if entry.snapshot_sha256 != snapshot_sha256 {
                return Err(proof_error(
                    "entry snapshot hash does not match proofs header",
                ));
            }
            let key = (entry.symbol.as_str(), entry.node_id, entry.kind);
            if let Some(prev) = previous
                && key <= prev
            {
                return Err(proof_error("entries are not strictly sorted"));
            }
            previous = Some(key);
        }
        Ok(Self {
            snapshot_sha256,
            entries,
        })
    }

    pub(crate) fn snapshot_sha256(&self) -> &str {
        &self.snapshot_sha256
    }

    pub(crate) fn entries(&self) -> &[ProofEntry] {
        &self.entries
    }

    pub(crate) fn is_proven(&self, symbol: &str, node_id: u64, kind: ProofKind) -> bool {
        self.entries
            .binary_search_by(|entry| {
                (entry.symbol.as_str(), entry.node_id, entry.kind).cmp(&(symbol, node_id, kind))
            })
            .ok()
            .is_some_and(|index| self.entries[index].snapshot_sha256 == self.snapshot_sha256)
    }

    pub(crate) fn validate_snapshot(&self, current: &str) -> R<()> {
        if self.snapshot_sha256 != current {
            return Err(proof_error(format!(
                "snapshot hash mismatch: artifact has {}, current is {current}",
                self.snapshot_sha256
            )));
        }
        for entry in &self.entries {
            if entry.snapshot_sha256 != current {
                return Err(proof_error("entry snapshot hash mismatch"));
            }
        }
        Ok(())
    }

    pub(crate) fn digest(&self) -> String {
        let mut bytes = Vec::new();
        bytes.extend_from_slice(b"AXIOM_PROOFS_V1\n");
        bytes.extend_from_slice(self.snapshot_sha256.as_bytes());
        bytes.push(b'\n');
        for entry in &self.entries {
            bytes.extend_from_slice(entry.symbol.as_bytes());
            bytes.push(b'\t');
            bytes.extend_from_slice(entry.node_id.to_string().as_bytes());
            bytes.push(b'\t');
            bytes.extend_from_slice(entry.kind.as_str().as_bytes());
            bytes.push(b'\t');
            bytes.extend_from_slice(entry.snapshot_sha256.as_bytes());
            bytes.push(b'\n');
        }
        sha256_hex(&bytes)
    }
}

#[derive(Clone, Debug)]
pub(crate) struct ElisionStats {
    mode: ElisionMode,
    guards_total: usize,
    guards_elided: usize,
    by_kind: BTreeMap<ProofKind, usize>,
    proofs_digest: String,
}

impl ElisionStats {
    pub(crate) fn new(mode: ElisionMode, proofs_digest: String) -> Self {
        Self {
            mode,
            guards_total: 0,
            guards_elided: 0,
            by_kind: BTreeMap::new(),
            proofs_digest,
        }
    }

    pub(crate) fn record_guard(&mut self, kind: ProofKind, elided: bool) {
        self.guards_total += 1;
        if elided {
            self.guards_elided += 1;
            *self.by_kind.entry(kind).or_insert(0) += 1;
        }
    }

    pub(crate) fn report(&self) -> ElisionReport {
        let by_kind = ProofKind::ALL
            .iter()
            .map(|kind| {
                (
                    kind.as_str().to_string(),
                    self.by_kind.get(kind).copied().unwrap_or(0) as u64,
                )
            })
            .collect();
        ElisionReport {
            mode: self.mode,
            guards_total: self.guards_total as u64,
            guards_elided: self.guards_elided as u64,
            by_kind,
            proofs_digest: self.proofs_digest.clone(),
        }
    }

    pub(crate) fn text(&self) -> String {
        let by_kind = ProofKind::ALL
            .iter()
            .map(|kind| {
                format!(
                    "{}:{}",
                    kind.as_str(),
                    self.by_kind.get(kind).copied().unwrap_or(0)
                )
            })
            .collect::<Vec<_>>()
            .join(",");
        format!(
            "mode={} guards_total={} guards_elided={} by_kind={} proofs_digest={}",
            self.mode.as_str(),
            self.guards_total,
            self.guards_elided,
            by_kind,
            self.proofs_digest
        )
    }
}
