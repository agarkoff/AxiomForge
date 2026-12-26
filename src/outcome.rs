//! Machine-readable verification decisions. Message text never selects a branch.
use super::{Env, N};
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Obligation {
    PreconditionDefined,
    DomainNonempty,
    PostconditionDefined,
    Existence,
    Uniqueness,
    BodySafety,
    ResultDomain,
    Postcondition,
}
impl Obligation {
    pub fn contract(self) -> bool {
        matches!(
            self,
            Self::PreconditionDefined
                | Self::DomainNonempty
                | Self::PostconditionDefined
                | Self::Existence
                | Self::Uniqueness
        )
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counterexample {
    pub obligation: Obligation,
    pub inputs: Env,
    pub outputs: Vec<N>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Kind {
    InvalidInput,
    Undefined,
    Refuted(Box<Counterexample>),
    NotApplicable,
    Unknown,
    Budget { resource: String },
    Internal,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub kind: Kind,
    pub message: String,
    pub context: Vec<String>,
}
impl Diagnostic {
    pub fn new(kind: Kind, message: impl Into<String>) -> Self {
        Self {
            kind,
            message: message.into(),
            context: vec![],
        }
    }
    pub fn context(mut self, s: impl Into<String>) -> Self {
        self.context.push(s.into());
        self
    }
    pub fn budget(resource: impl Into<String>) -> Self {
        let resource = resource.into();
        Self::new(
            Kind::Budget {
                resource: resource.clone(),
            },
            format!("BUDGET_EXHAUSTED: {resource}; obligation remains unproved"),
        )
    }
    pub fn refuted(obligation: Obligation, outputs: Vec<N>, message: impl Into<String>) -> Self {
        Self::new(
            Kind::Refuted(Box::new(Counterexample {
                obligation,
                inputs: Env::new(),
                outputs,
            })),
            message,
        )
    }
    pub fn into_refutation(self, o: Obligation) -> Self {
        if self.kind == Kind::Undefined {
            Self::refuted(o, vec![], self.message)
        } else {
            self
        }
    }
    pub fn with_inputs(mut self, m: &Env) -> Self {
        if let Kind::Refuted(c) = &mut self.kind {
            c.inputs = m.clone();
        }
        self
    }
    pub fn contract_failure(&self) -> bool {
        matches!(&self.kind,Kind::Refuted(c) if c.obligation.contract())
    }
    #[cfg(test)]
    pub fn contains(&self, s: &str) -> bool {
        self.to_string().contains(s)
    }
}
impl From<String> for Diagnostic {
    fn from(s: String) -> Self {
        Self::new(Kind::InvalidInput, s)
    }
}
impl From<&str> for Diagnostic {
    fn from(s: &str) -> Self {
        Self::from(s.to_string())
    }
}
impl std::fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        for c in self.context.iter().rev() {
            write!(f, "{c}: ")?
        }
        write!(f, "{}", self.message)?;
        if let Kind::Refuted(c) = &self.kind {
            write!(f, ", obligation {:?}, input {:?}", c.obligation, c.inputs)?;
        }
        Ok(())
    }
}
#[derive(Debug)]
pub enum Verification {
    Proven,
    Refuted(Diagnostic),
    NotApplicable(Diagnostic),
    Unknown(Diagnostic),
    BudgetExhausted(Diagnostic),
    InternalError(Diagnostic),
}
impl From<Result<Verification, Diagnostic>> for Verification {
    fn from(r: Result<Verification, Diagnostic>) -> Self {
        match r {
            Ok(v) => v,
            Err(d) => match d.kind {
                Kind::Refuted(_) => Self::Refuted(d),
                Kind::NotApplicable => Self::NotApplicable(d),
                Kind::Unknown => Self::Unknown(d),
                Kind::Budget { .. } => Self::BudgetExhausted(d),
                _ => Self::InternalError(d),
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Builtin, Solver, budget, leaf, parse};
    #[test]
    fn explicit_outcomes_and_witness() {
        let f = parse("fn f(x:Integer[0..2])->Integer[0..2] ensure result==x body 0")
            .unwrap()
            .remove(0);
        let Verification::Refuted(d) = Builtin.prove(&f, f.body.as_ref().unwrap()) else {
            panic!("expected refutation")
        };
        let Kind::Refuted(c) = d.kind else {
            panic!("missing witness")
        };
        assert_eq!(c.obligation, Obligation::Postcondition);
        assert_eq!(c.inputs["x"], 1.into());
        assert_eq!(c.outputs, vec![0.into()]);
        let f =
            parse("fn f(x:Integer)->Integer ensure result==x body if x*x==998001 then 0 else x")
                .unwrap()
                .remove(0);
        assert!(matches!(
            Builtin.prove(&f, f.body.as_ref().unwrap()),
            Verification::NotApplicable(_)
        ));
        let _scope = budget::Scope::new(budget::Limits {
            steps: 0,
            ..Default::default()
        });
        assert!(matches!(
            Builtin.prove(&f, &leaf("x")),
            Verification::BudgetExhausted(_)
        ));
    }
    #[test]
    fn message_does_not_change_category() {
        for message in [
            "proved",
            "ambiguous",
            "solver timeout",
            "no result",
            "BUDGET_EXHAUSTED",
        ] {
            let d = Diagnostic::new(Kind::Unknown, message);
            assert!(matches!(
                Verification::from(Err(d)),
                Verification::Unknown(_)
            ));
            let d = Diagnostic::new(Kind::Internal, message);
            assert!(matches!(
                Verification::from(Err(d)),
                Verification::InternalError(_)
            ));
        }
    }
}
