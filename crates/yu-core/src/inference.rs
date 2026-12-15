//! Decisions shared by constraint generation and consumers of solved schemes.

/// §4.7. Only local parameters of a value can be instantiated afresh.
/// Bindings captured from the surrounding environment keep their slots.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Instantiation {
    Fresh,
    Shared,
}

/// §4.7. Number of arguments that can be bound without starting a
/// computation. The final parameter always enters the body, even if
/// the result type of the body is another arrow.
#[derive(Clone, Copy)]
pub(crate) struct ValuePrefix(usize);

impl ValuePrefix {
    pub(crate) fn new(stages: impl Iterator<Item = bool>) -> Self {
        let mut stages = stages.peekable();
        let mut n = 0;
        while stages.next() == Some(true) && stages.peek().is_some() {
            n += 1;
        }
        Self(n)
    }

    pub(crate) fn application(self, supplied: usize, values_only: bool) -> Instantiation {
        if supplied <= self.0 && values_only {
            Instantiation::Fresh
        } else {
            Instantiation::Shared
        }
    }
}
