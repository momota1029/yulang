//! A known function accepts a scalar, a unary scalar callback, or either
//! (unused). Its result must be scalar. The callback is a variable in the
//! profile, so a chain of forwarding calls needs no cloning of bodies.
use super::{Action, Binding, Block, Entry, Join, Keys, Op, Value, may};

#[derive(Clone, Copy)]
pub(super) struct Summary {
    now: Profile,
    result: Shape,
}

impl Summary {
    pub(super) fn is_scalar(self) -> bool {
        matches!(self.result, Shape::Scalar)
    }

    pub(super) fn may_send(self) -> bool {
        self.now.sends != 0
    }

    // Both strict operands have already returned at a dynamic selection.
    // Check the concrete pair, excluding the cost and effects of choosing it.
    pub(super) fn selected_call(self, callback: Option<Self>) -> Option<(u8, Keys)> {
        let arg = callback.map_or(Shape::Scalar, |s| s.result);
        let now = Self::read(self.result).call(Self::read(arg))?;
        (now.need == Need::Either && now.invoke.is_none()).then_some((now.depth, now.sends))
    }

    // Only closed calls may replace an entry shared by all callers.
    // A direct caller can still evaluate a parameterized body directly.
    pub(super) fn direct_height(self) -> Option<u8> {
        let p = self.now;
        (p.need == Need::Either && p.sends == 0 && p.invoke.is_none()).then_some(p.depth)
    }

    // A successful body analysis excludes handler installation and escape.
    // Export its contract even if it sends requests or exceeds the depth cap.
    pub(super) fn refine(self, value: &mut Value) {
        if let Shape::Function(body) = self.result
            && let Value::Function { sends, watches } = value
        {
            if body.need != Need::Callback {
                *sends = Some(body.sends);
            }
            if body.need != Need::Scalar {
                *watches = Some(0);
            }
        }
    }

    fn read(result: Shape) -> Self {
        Self {
            now: Profile::LEAF,
            result,
        }
    }

    fn scalar(self) -> Option<Profile> {
        match self.result {
            Shape::Scalar => Some(self.now),
            Shape::Formal => self.now.require(Need::Scalar),
            Shape::Function(_) => None,
        }
    }

    fn call(self, arg: Self) -> Option<Profile> {
        use Shape::*;
        let eval = self.now.join(arg.now)?;
        let body = match (self.result, arg.result) {
            (Formal, Scalar) => Profile {
                need: Need::Callback,
                depth: 0,
                invoke: Some(0),
                sends: 0,
            },
            // Forward the current parameter, retaining the callee's demand
            // and its symbolic invocation depth.
            (Function(p), Formal) => p,
            (Function(p), Scalar) if p.need != Need::Callback => p.closed(),
            (Function(p), Function(q)) if p.need != Need::Scalar && q.need != Need::Callback => {
                p.plug(q)
            }
            _ => return None,
        };
        Some(eval.join(body)?.enter())
    }
}

pub(super) fn infer(
    pc: usize,
    op: &Op,
    refs: &[Binding],
    fs: &[Option<Summary>],
    block: &Block,
    joins: &[Join],
) -> Option<Summary> {
    use Op::*;
    use Shape::*;
    let now = match *op {
        Lit(_) => return Some(Summary::read(Scalar)),
        Var(_) => {
            let result = match refs[pc] {
                Binding::Formal(_) => Formal,
                Binding::Scalar => Scalar,
                Binding::Bound(i) => {
                    let rhs = fs[i]?;
                    // Do not give a captured parameter the identity of the
                    // current parameter. Strict reads cost one frame.
                    if rhs.now.need != Need::Either || matches!(rhs.result, Formal) {
                        return None;
                    }
                    rhs.result
                }
                _ => return None,
            };
            return Some(Summary::read(result));
        }
        Lam(body) if !matches!(refs[pc], Binding::Captures) => {
            return Some(Summary::read(Function(fs[body]?.scalar()?)));
        }
        Pair(x, y) if block.binary.is_some() => fs[x]?.scalar()?.join(fs[y]?.scalar()?)?.enter(),
        Branch(c, x, y) => {
            let (x, y) = (fs[x]?, fs[y]?);
            let (arms, result) = match (x.result, y.result) {
                (Function(a), Function(b)) => (x.now.join(y.now)?, Function(a.join(b)?)),
                (Formal, Formal) => (x.now.join(y.now)?, Formal),
                _ => (x.scalar()?.join(y.scalar()?)?, Scalar),
            };
            return Some(Summary {
                now: fs[c]?.scalar()?.join(arms)?.enter(),
                result,
            });
        }
        Request(_, x) => {
            let Entry::Then { join, .. } = block.entry else {
                unreachable!()
            };
            let Action::Send { slot, .. } = joins[join].action else {
                unreachable!()
            };
            let mut p = fs[x]?.scalar()?.enter();
            p.sends |= may(slot);
            p
        }
        App(f, arg) => fs[f]?.call(fs[arg]?)?,
        _ => return None,
    };
    Some(Summary {
        now,
        result: Scalar,
    })
}

#[derive(Clone, Copy)]
enum Shape {
    Scalar,
    Formal,
    Function(Profile),
}

#[derive(Clone, Copy, PartialEq)]
enum Need {
    Either,
    Scalar,
    Callback,
}

// See Yulang.DirectCalls. If invoked, the callback contributes its possible
// sends and its depth plus the deepest offset at which it may be entered.
// Saturation stays above the direct limit, even across long chains.
#[derive(Clone, Copy)]
struct Profile {
    need: Need,
    sends: Keys,
    depth: u8,
    invoke: Option<u8>,
}

impl Profile {
    const LEAF: Self = Self {
        need: Need::Either,
        sends: 0,
        depth: 1,
        invoke: None,
    };

    fn require(mut self, need: Need) -> Option<Self> {
        if self.need == Need::Either {
            self.need = need;
        }
        (need == Need::Either || need == self.need).then_some(self)
    }

    fn join(self, other: Self) -> Option<Self> {
        Some(Self {
            need: self.require(other.need)?.need,
            sends: self.sends | other.sends,
            depth: self.depth.max(other.depth),
            invoke: self.invoke.max(other.invoke),
        })
    }

    fn enter(self) -> Self {
        Self {
            depth: self.depth.saturating_add(1),
            invoke: self.invoke.map(|d| d.saturating_add(1)),
            ..self
        }
    }

    fn closed(self) -> Self {
        debug_assert!(self.invoke.is_none());
        Self {
            need: Need::Either,
            ..self
        }
    }

    fn plug(mut self, callback: Self) -> Self {
        debug_assert!(callback.invoke.is_none());
        if let Some(offset) = self.invoke.take() {
            self.depth = self.depth.max(offset.saturating_add(callback.depth));
            self.sends |= callback.sends;
        }
        self.closed()
    }
}
