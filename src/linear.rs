//! Normalize total integer expressions to c + sum(k_i * x_i).
//! Reject partial operators even when multiplied by zero.
use super::*;
#[derive(Default, PartialEq)]
struct Form {
    constant: N,
    coeff: Map<String, N>,
}
impl Form {
    fn scale(mut self, n: N) -> Self {
        self.constant *= &n;
        for v in self.coeff.values_mut() {
            *v *= &n
        }
        self.coeff.retain(|_, v| *v != N::from(0));
        self
    }
    fn add(mut self, other: Self) -> Self {
        self.constant += other.constant;
        for (k, v) in other.coeff {
            *self.coeff.entry(k).or_default() += v
        }
        self.coeff.retain(|_, v| *v != N::from(0));
        self
    }
    fn parse(x: &E) -> Option<Self> {
        if x.1.is_empty() {
            let mut f = Self::default();
            if let Ok(n) = x.0.parse::<N>() {
                f.constant = n
            } else if matches!(x.0.as_str(), "true" | "false") {
                return None;
            } else {
                f.coeff.insert(x.0.clone(), 1.into());
            }
            return Some(f);
        }
        if !matches!(x.0.as_str(), "neg" | "+" | "-" | "*") {
            return None;
        }
        let a = Self::parse(&x.1[0])?;
        if x.0 == "neg" {
            return Some(a.scale((-1).into()));
        }
        let b = Self::parse(&x.1[1])?;
        match x.0.as_str() {
            "+" => Some(a.add(b)),
            "-" => Some(a.add(b.scale((-1).into()))),
            "*" if a.coeff.is_empty() => Some(b.scale(a.constant)),
            "*" if b.coeff.is_empty() => Some(a.scale(b.constant)),
            _ => None,
        }
    }
    fn expression(self) -> E {
        let mut terms = vec![];
        for (k, v) in self.coeff {
            let negative = v < N::from(0);
            let magnitude = if negative { -v } else { v };
            let term = if magnitude == N::from(1) {
                leaf(&k)
            } else {
                bin("*", leaf(&magnitude.to_string()), leaf(&k))
            };
            terms.push((negative, term));
        }
        if self.constant != N::from(0) {
            let negative = self.constant < N::from(0);
            let n = if negative {
                -self.constant
            } else {
                self.constant
            };
            terms.push((negative, leaf(&n.to_string())));
        }
        terms.sort_by_key(|(negative, _)| *negative);
        terms
            .into_iter()
            .fold(None, |acc, (negative, x)| {
                Some(match acc {
                    Some(a) => bin(if negative { "-" } else { "+" }, a, x),
                    None if negative => e("neg", vec![x]),
                    None => x,
                })
            })
            .unwrap_or_else(|| leaf("0"))
    }
}
pub(super) fn solve(f: &Fun) -> Option<E> {
    if f.out.boolean() || f.q.0 != "==" {
        return None;
    }
    let mut delta = Form::parse(&f.q.1[0])?.add(Form::parse(&f.q.1[1])?.scale((-1).into()));
    let k = delta.coeff.remove("result")?;
    if k != N::from(1) && k != N::from(-1) {
        return None;
    }
    Some(delta.scale(-k).expression())
}
pub(super) fn equivalent(a: &E, b: &E) -> bool {
    matches!((Form::parse(a),Form::parse(b)),(Some(x),Some(y)) if x==y)
}
