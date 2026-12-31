//! A function passed through repeated activations of one parameter.
//! The innermost edge comes first, as on the return path. Reversing
//! a run to pass an argument reverses both the sign and the stride.
use super::*;

#[cfg(test)]
mod tests;

impl Transport {
    // CallbackRuns.covered. A single activation interval must cover
    // both endpoints of this increasing progression.
    pub(in super::super) fn covered(
        self,
        len: usize,
        stride: usize,
        start: usize,
        n: usize,
    ) -> bool {
        let Crossing::Guard(first) = self.edge else {
            return false;
        };
        let Some(offset) = first.checked_sub(start) else {
            return false;
        };
        offset < n && (len - 1) * stride < n - offset
    }

    pub(in super::super) fn at(self, offset: usize) -> Self {
        let edge = match self.edge {
            Crossing::Guard(id) => Crossing::Guard(id + offset),
            Crossing::Release(id) => Crossing::Release(id - offset),
        };
        Self { edge, ..self }
    }
}

impl GuardRun {
    fn after(self, used: usize) -> Self {
        debug_assert!(used < self.len);
        Self {
            first: self.first.at(used * self.stride),
            len: self.len - used,
            ..self
        }
    }

    pub(super) fn single(first: Transport) -> Self {
        Self {
            first,
            len: 1,
            stride: 1,
        }
    }

    fn outer(self) -> Transport {
        self.first.at((self.len - 1) * self.stride)
    }

    // Require the exact identifier, not just a matching permission.
    // A skipped activation, for instance, can change the stride.
    fn extend(self, t: Transport) -> Option<Self> {
        let (Crossing::Guard(start), Crossing::Guard(next)) = (self.first.edge, t.edge) else {
            return None;
        };
        if self.first.grant != t.grant || next <= start {
            return None;
        }
        let stride = if self.len == 1 {
            next - start
        } else {
            self.stride
        };
        if stride.checked_mul(self.len)? != next - start {
            return None;
        }
        Some(Self {
            len: self.len + 1,
            stride,
            ..self
        })
    }

    // CallbackRuns.argument, reverse_offset and fixed. Only mobile
    // values need to cross, including callbacks inside a product.
    pub(in super::super) fn incoming(self, v: &mut V) {
        if v.mobile() {
            let inverse = Self {
                first: self.outer().inverse(),
                ..self
            };
            *v = std::mem::replace(v, V::Unit).transported(inverse);
        }
    }

    // Half-open indices of the guards whose activations are leaving.
    fn leaving(self, ids: &std::ops::Range<usize>) -> Option<std::ops::Range<usize>> {
        let Crossing::Guard(start) = self.first.edge else {
            return None;
        };
        let before = |end: usize| {
            end.saturating_sub(start)
                .div_ceil(self.stride)
                .min(self.len)
        };
        let range = before(ids.start)..before(ids.end);
        (!range.is_empty()).then_some(range)
    }
}

impl V {
    pub(super) fn wrap(mut self, mut next: GuardRun, source: Boundary) -> Self {
        while let Self::Crossed(mut pair, prior) = self {
            let run = pair.0;
            if run.outer().inverse() != next.first {
                if matches!((source, prior), (Boundary::Parameter, Boundary::Parameter))
                    && let Some(longer) = run.extend(next.first)
                {
                    debug_assert_eq!(next.len, 1);
                    Rc::make_mut(&mut pair).0 = longer;
                    return Self::Crossed(pair, prior);
                }
                self = Self::Crossed(pair, prior);
                break;
            }

            // CallbackRuns.outer and repay. If the strides differ only
            // the first pair matches. The next pair may be on another
            // wrapper when the shorter progression ends.
            let paid = if run.stride == next.stride {
                run.len.min(next.len)
            } else {
                1
            };
            self = if paid == run.len {
                Rc::unwrap_or_clone(pair).1
            } else {
                Rc::make_mut(&mut pair).0.len -= paid;
                Self::Crossed(pair, prior)
            };
            if paid == next.len {
                return self;
            }
            next = next.after(paid);
        }
        Self::Crossed(Rc::new((next, self)), source)
    }

    // A returned parameter leaves the receiving scope. Callback edges
    // still balance their arguments. Keep closure environments opaque.
    pub(super) fn leave_parameters(mut self, ids: std::ops::Range<usize>) -> Self {
        let mut prefix = smallvec::SmallVec::<[(GuardRun, Boundary); 2]>::new();
        while let Self::Crossed(pair, source) = self {
            let run = pair.0;
            if matches!(source, Boundary::Parameter)
                && let Some(gone) = run.leaving(&ids)
            {
                // CallbackRuns.leave. Save the newest part first so
                // reconstruction wraps the older part first.
                if gone.end < run.len {
                    prefix.push((run.after(gone.end), source));
                }
                if gone.start > 0 {
                    prefix.push((
                        GuardRun {
                            len: gone.start,
                            ..run
                        },
                        source,
                    ));
                }
            } else if matches!(pair.1, Self::Crossed(..)) {
                prefix.push((run, source));
            } else {
                self = Self::Crossed(pair, source);
                break;
            }
            self = Rc::unwrap_or_clone(pair).1;
        }
        for (run, source) in prefix.into_iter().rev() {
            self = Self::Crossed(Rc::new((run, self)), source);
        }
        self
    }
}
