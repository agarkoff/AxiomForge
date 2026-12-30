// Rust reference for bench/array_pass.ax: same CLI and same 32-element probe
// per iteration. black_box keeps the compiler from hoisting the probe out of
// the loop, matching the ahead-of-time code emitted for the AxiomForge loop.
use std::env;
use std::hint::black_box;

fn main() {
    let args: Vec<String> = env::args().collect();
    let raw = args.get(1).expect("array argument");
    let n: i64 = args.get(2).expect("iterations argument").parse().unwrap();
    let inner = raw.trim().trim_start_matches('[').trim_end_matches(']');
    let a: Vec<i64> = if inner.trim().is_empty() {
        Vec::new()
    } else {
        inner.split(',').map(|part| part.trim().parse().unwrap()).collect()
    };
    let mut hits: i64 = 0;
    for _ in 0..n {
        let a = black_box(&a);
        let ok = a[0] == a[1]
            && a[2] == a[3]
            && a[4] == a[5]
            && a[6] == a[7]
            && a[8] == a[9]
            && a[10] == a[11]
            && a[12] == a[13]
            && a[14] == a[15]
            && a[16] == a[17]
            && a[18] == a[19]
            && a[20] == a[21]
            && a[22] == a[23]
            && a[24] == a[25]
            && a[26] == a[27]
            && a[28] == a[29]
            && a[30] == a[32];
        if ok {
            hits += 1;
        }
    }
    println!("{hits}");
}
