use crate::R;
use crate::budget;
use crate::outcome::{Diagnostic, Kind};

pub(crate) const ARTIFACT_MARKER: &str = "__AXIOM_ARTIFACT_SHA256__ ";

pub(crate) fn sha256_hex(bytes: &[u8]) -> String {
    use sha2::{Digest, Sha256};
    let digest = Sha256::digest(bytes);
    digest.iter().map(|b| format!("{b:02x}")).collect()
}

pub(super) fn write_meta(path: &str, marker: Option<&str>, stats: &budget::Stats) -> R<()> {
    let marker = marker
        .unwrap_or("")
        .strip_prefix(ARTIFACT_MARKER)
        .unwrap_or(marker.unwrap_or(""))
        .replace('\n', " ");
    let phase = stats.phase.replace('\n', " ");
    let text = format!(
        "marker {}\nstats {} {} {} {} {}\nphase {}\n",
        marker, stats.candidates, stats.steps, stats.nodes, stats.calls, stats.elapsed_ms, phase
    );
    std::fs::write(path, text).map_err(|e| Diagnostic::new(Kind::Internal, e.to_string()))
}

pub(super) fn read_meta(path: &str) -> R<(String, budget::Stats)> {
    let text = std::fs::read_to_string(path)
        .map_err(|e| Diagnostic::new(Kind::Internal, e.to_string()))?;
    let mut marker = None;
    let mut stats = budget::Stats::default();
    for line in text.lines() {
        if let Some(value) = line.strip_prefix("marker ") {
            marker = Some(value.trim().to_string());
        } else if let Some(value) = line.strip_prefix("stats ") {
            let parts = value.split_whitespace().collect::<Vec<_>>();
            if parts.len() == 5 {
                stats.candidates = parts[0].parse().unwrap_or(0);
                stats.steps = parts[1].parse().unwrap_or(0);
                stats.nodes = parts[2].parse().unwrap_or(0);
                stats.calls = parts[3].parse().unwrap_or(0);
                stats.elapsed_ms = parts[4].parse().unwrap_or(0);
            }
        } else if let Some(value) = line.strip_prefix("phase ") {
            stats.phase = value.to_string();
        }
    }
    let marker = marker.filter(|m| !m.is_empty()).ok_or_else(|| {
        Diagnostic::new(
            Kind::Internal,
            "worker did not report verified artifact hash",
        )
    })?;
    Ok((marker, stats))
}
