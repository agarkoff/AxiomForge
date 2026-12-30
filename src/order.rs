//! Exact finite reduction for formulas that observe only order and equality.
//! Between consecutive constants, any assignment uses at most one distinct
//! position per numeric input plus two candidate outputs. Compress these
//! positions in order, preserving ties. Comparisons, guards and selection
//! commute with this mapping. Arithmetic on variables does not.
use super::*;
use std::collections::BTreeSet;

fn collect(x: &E, cuts: &mut BTreeSet<N>) -> bool {
    if x.1.is_empty() {
        if let Ok(n) = x.0.parse::<N>() {
            cuts.insert(n);
        }
        return true;
    }
    if x.0 == "neg"
        && x.1[0].1.is_empty()
        && let Ok(n) = x.1[0].0.parse::<N>()
    {
        cuts.insert(-n);
        return true;
    }
    matches!(
        x.0.as_str(),
        "==" | "!=" | "<" | "<=" | ">" | ">=" | "and" | "or" | "not" | "if" | "guard"
    ) && x.1.iter().all(|v| collect(v, cuts))
}

pub(super) fn representatives(f: &Fun, b: &E) -> Option<Vec<N>> {
    let mut cuts = BTreeSet::new();
    for x in [&f.p, &f.q, b] {
        if !collect(x, &mut cuts) {
            return None;
        }
    }
    for t in f.args.iter().map(|(_, t)| t).chain([&f.out]) {
        if let Ty::Int(lo, hi) = t {
            cuts.extend(lo.iter().chain(hi).cloned());
        }
    }
    let width = f.args.iter().filter(|(_, t)| !t.boolean()).count() + 2;
    if width > 32 || cuts.len() > 128 {
        return None;
    }
    let mut points = vec![];
    if let Some(first) = cuts.first() {
        for i in (1..=width).rev() {
            points.push(first - i)
        }
    } else {
        points.extend((0..width).map(N::from))
    }
    let mut it = cuts.iter().peekable();
    while let Some(n) = it.next() {
        points.push(n.clone());
        for i in 1..=width {
            let x = n + i;
            if it.peek().is_some_and(|next| x >= **next) {
                break;
            }
            points.push(x);
        }
    }
    Some(points)
}

pub(super) fn axis(t: &Ty, points: &[N]) -> Vec<N> {
    match t {
        Ty::Bool => vec![0.into(), 1.into()],
        Ty::Text
        | Ty::Array(_)
        | Ty::Slice(_)
        | Ty::Record(_)
        | Ty::Enum(_)
        | Ty::Option(_)
        | Ty::Result(..)
        | Ty::List(_)
        | Ty::Map(..) => vec![],
        Ty::Int(l, h) => points
            .iter()
            .filter(|n| l.as_ref().is_none_or(|a| a <= *n) && h.as_ref().is_none_or(|a| a >= *n))
            .cloned()
            .collect(),
    }
}
