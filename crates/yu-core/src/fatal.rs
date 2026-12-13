//! A terminal outcome has no operation mark, payload for a handler or
//! resumption. Only the host running a program observes the diagnostic.
use num_bigint::BigInt;
use std::sync::Arc;

#[must_use]
#[derive(Debug, PartialEq, Eq)]
pub enum Exit<T> {
    Return(T),
    Abort(Arc<str>),
}

impl<T> Exit<T> {
    pub fn require(value: Option<T>, missing: impl FnOnce() -> Arc<str>) -> Self {
        match value {
            Some(x) => Self::Return(x),
            None => Self::Abort(missing()),
        }
    }

    pub fn map<U>(self, next: impl FnOnce(T) -> U) -> Exit<U> {
        match self {
            Self::Return(x) => Exit::Return(next(x)),
            Self::Abort(msg) => Exit::Abort(msg),
        }
    }
}

/// Checked conversion guards both negative subscripts and positive
/// integers wider than a host pointer. No formatting on the success path.
pub fn index<'a, T>(xs: &'a [T], position: &BigInt) -> Exit<&'a T> {
    let item = usize::try_from(position).ok().and_then(|i| xs.get(i));
    Exit::require(item, || {
        format!("index {position} out of bounds for length {}", xs.len()).into()
    })
}
