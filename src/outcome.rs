//! Machine-readable verification decisions. Message text never selects a branch.
use super::{Env, N};
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Obligation {
    Postcondition,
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
            write!(f, "{c}: ")?;
        }
        write!(f, "{}", self.message)?;
        if let Kind::Refuted(c) = &self.kind {
            write!(f, ", obligation {:?}, input {:?}", c.obligation, c.inputs)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn diagnostic_display_keeps_context() {
        let d = Diagnostic::new(Kind::Unknown, "solver timeout").context("fn f");
        assert_eq!(d.to_string(), "fn f: solver timeout");
        let d = Diagnostic::new(Kind::Internal, "internal");
        assert!(matches!(d.kind, Kind::Internal));
    }
}
