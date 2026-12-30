// Rust reference for bench/numeric_loop.ax: same CLI, same arithmetic, same result.
use std::env;

fn main() {
    let rounds: i64 = env::args().nth(1).expect("rounds argument").parse().unwrap();
    let mut acc: i64 = 1;
    for _ in 0..rounds {
        acc = (acc * 1_103_515_245 + 12_345) % 2_147_483_648;
    }
    println!("{acc}");
}
