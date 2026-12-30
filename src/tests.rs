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
    let artifact = modules::encode_artifact(&program, bodies);
    let (parsed, parsed_bodies) = modules::decode_artifact(&artifact).unwrap();
    assert_eq!(parsed.root, 0);
    assert_eq!(parsed.modules.len(), 1);
    assert_eq!(parsed.modules[0].source, source);
    assert_eq!(parsed_bodies, bodies);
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
    let artifact = modules::encode_artifact(&program, "main\tl.LIMIT\n");
    let (parsed, bodies) = modules::decode_artifact(&artifact).unwrap();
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
