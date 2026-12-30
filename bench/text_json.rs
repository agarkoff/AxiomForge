// Rust reference for bench/text_json.ax: equivalent split/join/search and
// JSON-shaped length without an external JSON dependency.
use std::env;

fn main() {
    let rounds: i64 = env::args().nth(1).expect("rounds argument").parse().unwrap();
    let mut checksum: i64 = 0;
    for _ in 0..rounds {
        let joined = "alpha,beta,,gamma".split(',').collect::<Vec<_>>().join("|");
        let bytes = joined.as_bytes();
        let pos: i64 = if joined.contains("gamma") {
            let at = joined.find("gamma").unwrap();
            // AxiomForge text_index_of counts Unicode scalar values.
            joined[..at].chars().count() as i64
        } else {
            -1
        };
        let n = r#"{"amount":1500,"name":"deposit"}"#.len() as i64;
        checksum += joined.chars().count() as i64 + pos + n;
        let _ = bytes;
    }
    println!("{checksum}");
}
