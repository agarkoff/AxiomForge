use super::*;

#[test]
fn verified_artifact_roundtrip_and_tamper_detection() {
    let source = "entry fn f() -> Integer\n    ensure result == 1\n    body 1\n";
    let bodies = "f\t1\n";
    let program = modules::LoadedProgram {
        modules: vec![modules::SourceModule {
            name: "f".into(),
            path: "f.ax".into(),
            source: source.into(),
            span: source_full_span(source),
            imports: vec![],
        }],
        root: 0,
    };
    let snapshot = modules::snapshot_sha256(&program);
    let proofs = proofs::ProofSet::empty(snapshot);
    let artifact = modules::encode_artifact(&program, bodies, &proofs);
    let (parsed, parsed_bodies, parsed_proofs) = modules::decode_artifact(&artifact).unwrap();
    assert_eq!(parsed.root, 0);
    assert_eq!(parsed.modules.len(), 1);
    assert_eq!(parsed.modules[0].source, source);
    assert_eq!(parsed_bodies, bodies);
    assert_eq!(parsed_proofs, proofs);
    let digest = sha256_hex(&artifact);
    let mut changed = artifact.clone();
    changed.push(b' ');
    assert_ne!(sha256_hex(&changed), digest);
    let mut bad_source = artifact.clone();
    let source_pos = artifact
        .windows(source.len())
        .position(|w| w == source.as_bytes())
        .unwrap();
    bad_source[source_pos] = b'x';
    assert!(modules::decode_artifact(&bad_source).is_err());
    let truncated = &artifact[..modules::artifact_magic().len() + 2];
    assert!(modules::decode_artifact(truncated).is_err());
}

#[test]
fn module_artifact_detects_imported_source_tamper() {
    let lib = "const LIMIT: Integer = 10\n";
    let main = "import lib as l\n\nentry fn main() -> Integer\n    ensure result == l.LIMIT\n    body l.LIMIT\n";
    let program = modules::LoadedProgram {
        modules: vec![
            modules::SourceModule {
                name: "lib".into(),
                path: "lib.ax".into(),
                source: lib.into(),
                span: source_full_span(lib),
                imports: vec![],
            },
            modules::SourceModule {
                name: "main".into(),
                path: "main.ax".into(),
                source: main.into(),
                span: source_full_span(main),
                imports: vec![("l".into(), 0)],
            },
        ],
        root: 1,
    };
    let snapshot = modules::snapshot_sha256(&program);
    let proofs = proofs::ProofSet::empty(snapshot);
    let artifact = modules::encode_artifact(&program, "main\tl.LIMIT\n", &proofs);
    let (parsed, bodies, _parsed_proofs) = modules::decode_artifact(&artifact).unwrap();
    assert_eq!(parsed.root, 1);
    assert_eq!(parsed.modules.len(), 2);
    assert_eq!(parsed.modules[0].source, lib);
    assert_eq!(parsed.modules[1].imports, vec![("l".to_string(), 0)]);
    assert_eq!(bodies, "main\tl.LIMIT\n");

    let mut bad = artifact.clone();
    let pos = bad
        .windows(lib.len())
        .position(|w| w == lib.as_bytes())
        .unwrap();
    bad[pos] = b'X';
    let error = modules::decode_artifact(&bad).unwrap_err().to_string();
    assert!(error.contains("hash mismatch"), "{error}");
    assert!(modules::decode_artifact(&artifact[..artifact.len() / 2]).is_err());
}

#[test]
fn artifact_v3_proofs_roundtrip_and_integrity() {
    let source = "entry proc f(a: Array<Integer>) -> Integer\n    reads a\n    ensure true\n{ return a[0]; }\n";
    let program = modules::LoadedProgram {
        modules: vec![modules::SourceModule {
            name: "f".into(),
            path: "f.ax".into(),
            source: source.into(),
            span: source_full_span(source),
            imports: vec![],
        }],
        root: 0,
    };
    let snapshot = modules::snapshot_sha256(&program);
    let proofs = proofs::ProofSet::new(
        snapshot.clone(),
        vec![
            proofs::ProvenObligation {
                symbol: "f".into(),
                node_id: 8,
                kind: proofs::ProofKind::BoundsWrite,
            },
            proofs::ProvenObligation {
                symbol: "f".into(),
                node_id: 2,
                kind: proofs::ProofKind::BoundsRead,
            },
            proofs::ProvenObligation {
                symbol: "f".into(),
                node_id: 2,
                kind: proofs::ProofKind::BoundsRead,
            },
        ],
    );
    assert_eq!(proofs.entries().len(), 2);
    assert!(proofs.is_proven("f", 2, proofs::ProofKind::BoundsRead));
    assert!(proofs.is_proven("f", 8, proofs::ProofKind::BoundsWrite));
    assert!(!proofs.is_proven("f", 2, proofs::ProofKind::BoundsWrite));
    assert_eq!(proofs.digest(), proofs.digest());
    proofs.validate_snapshot(&snapshot).unwrap();
    let mismatch = proofs
        .validate_snapshot("0000000000000000000000000000000000000000000000000000000000000000");
    assert!(matches!(mismatch.unwrap_err().kind, Kind::Internal));

    let artifact = modules::encode_artifact(&program, "", &proofs);
    let (_, _, decoded) = modules::decode_artifact(&artifact).unwrap();
    assert_eq!(decoded, proofs);

    let legacy = String::from_utf8(artifact.clone())
        .unwrap()
        .replacen("AXIOM_VERIFIED_V3", "AXIOM_VERIFIED_V2", 1)
        .into_bytes();
    let error = modules::decode_artifact(&legacy).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("incompatible verified artifact header"),
        "{error}"
    );

    let mut tampered = String::from_utf8(artifact.clone()).unwrap();
    let line_start = tampered.find("proof f 2 BoundsRead ").unwrap();
    let hash_start = line_start + "proof f 2 BoundsRead ".len();
    tampered.replace_range(hash_start..hash_start + 64, &"0".repeat(64));
    let error = modules::decode_artifact(tampered.as_bytes()).unwrap_err();
    assert!(matches!(error.kind, Kind::Internal), "{error}");
    assert!(
        error.to_string().contains("invalid proofs section"),
        "{error}"
    );

    let error = modules::decode_artifact(&artifact[..artifact.len() - 8]).unwrap_err();
    assert!(matches!(error.kind, Kind::Internal), "{error}");
}

#[test]
fn const_declaration_accepts_optional_semicolon() {
    let module = parse_module(
        "const X: Integer = 1;\nconst Y: Integer = X\nentry fn main() -> Integer\n    ensure result == Y\n    body Y\n",
    )
    .unwrap();
    assert_eq!(module.consts.len(), 2);
    assert_eq!(module.consts[0].name, "X");
    assert_eq!(module.consts[1].name, "Y");
}

#[test]
fn entry_is_declared_in_source() {
    let module = parse_module("entry fn f()->Integer ensure result==1 body 1").unwrap();
    assert!(module.funs[0].entry);
    assert!(
        parse_module(
            "entry fn f()->Integer ensure result==1 body 1 entry fn g()->Integer ensure result==2 body 2"
        )
        .is_err()
    );
    assert!(parse_module("entry type A = Integer[0..1]").is_err());
    assert!(parse_module("entry fn entry()->Integer ensure result==1 body 1").is_err());
}
