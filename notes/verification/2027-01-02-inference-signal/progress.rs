// The positive observations of a declaration arrive at most once, after
// publication, in no particular order. Missing and negative observations
// never send an event. They force the ordinary ordered guard.
#[derive(Clone, Copy)]
pub(super) struct Progress {
    pending: usize,
    first: usize,
    written: bool,
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub(super) enum Verdict {
    Scan,
    Accept,
    Reject { ordinal: usize, written: bool },
}

impl Progress {
    pub(super) fn new(n: usize) -> Self {
        Self {
            pending: n,
            first: usize::MAX,
            written: false,
        }
    }

    pub(super) fn observe(&mut self, ordinal: usize, same: bool, written: bool) {
        self.pending = self.pending.checked_sub(1).expect("duplicate notification");
        if !same && ordinal < self.first {
            self.first = ordinal;
            self.written = written;
        }
    }

    pub(super) fn verdict(self) -> Verdict {
        if self.pending != 0 {
            Verdict::Scan
        } else if self.first == usize::MAX {
            Verdict::Accept
        } else {
            Verdict::Reject {
                ordinal: self.first,
                written: self.written,
            }
        }
    }
}
