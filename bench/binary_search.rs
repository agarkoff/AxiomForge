// Rust reference for bench/binary_search.ax: same CLI, same loop, same result.
use std::env;

fn main() {
    let args: Vec<String> = env::args().collect();
    let raw = args.get(1).expect("array argument");
    let rounds: i64 = args.get(2).expect("rounds argument").parse().unwrap();
    let inner = raw.trim().trim_start_matches('[').trim_end_matches(']');
    let a: Vec<i64> = if inner.trim().is_empty() {
        Vec::new()
    } else {
        inner.split(',').map(|part| part.trim().parse().unwrap()).collect()
    };
    let mut found: i64 = 0;
    for r in 0..rounds {
        let mut lo: i64 = 0;
        let mut hi: i64 = a.len() as i64 - 1;
        let key = r;
        while lo <= hi {
            let mid = lo + (hi - lo) / 2;
            let value = a[mid as usize];
            if value < key {
                lo = mid + 1;
            } else if value > key {
                hi = mid - 1;
            } else {
                found += mid;
                break;
            }
        }
    }
    println!("{found}");
}
