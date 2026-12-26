//! Candidate construction from conjunctions and conditional equalities.
//! Extraction is not proof: every original clause remains in the obligation.
use super::*;
fn extract(f: &Fun, q: &E) -> Option<E> {
    if q.0 == "and" {
        return extract(f, &q.1[0]).or_else(|| extract(f, &q.1[1]));
    }
    if q.0 == "if" && !mentions(&q.1[0], "result") {
        return Some(e(
            "if",
            vec![q.1[0].clone(), extract(f, &q.1[1])?, extract(f, &q.1[2])?],
        ));
    }
    let mut clause = f.clone();
    clause.q = q.clone();
    equality(&clause)
}
pub(super) fn candidate(f: &Fun) -> Option<E> {
    extract(f, &f.q)
}
