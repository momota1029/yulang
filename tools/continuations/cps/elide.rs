//! Static removal of fresh higher-order protection in the strict dialect.
//! A known callback can only send a bounded set of operations and return
//! a scalar. Its receiver can only invoke the formal on scalar inputs or
//! resume its own local handlers. All other transfers stay dynamic.
use super::Op;
use super::lower::{Action, Analysis, Block, Entry, Finish, Join};

mod bindings;
mod direct;
pub mod known;
use bindings::{Binding, resolve};

type Keys = u64;

pub fn plan(
    source: &[Op],
    blocks: &mut [Block],
    joins: &mut Vec<Join>,
    parents: &[u8],
    analysis: Analysis,
    selective: bool,
) -> known::Plan {
    // One scope per use. Never pick one of several environments for a shared cell.
    if analysis == Analysis::Guarded || parents.iter().any(|&n| n > 1) {
        return known::Plan::default();
    }
    let calls = selective && analysis != Analysis::Boundaries;
    let mut has_direct_call = false;
    let mut has_choice = false;
    let mut has_sending_call = false;
    let refs = resolve(source, blocks);
    let mut facts = Vec::with_capacity(source.len());
    let mut summaries = calls.then(|| Vec::with_capacity(source.len()));
    let mut kept = 0;
    for (pc, op) in source.iter().enumerate() {
        let mut fact = analyze(pc, op, &refs, &facts, blocks, joins);
        if let Some(fs) = &mut summaries {
            let summary = direct::infer(pc, op, &refs, fs, &blocks[pc], joins);
            if let Some(s) = summary {
                s.refine(&mut fact.value);
            }
            fs.push(summary);
            super::lower::promote(
                pc,
                blocks,
                joins,
                &mut kept,
                summary.and_then(direct::Summary::direct_height),
            );
            has_sending_call |= matches!(analysis, Analysis::Effectful | Analysis::Multi)
                && matches!(*op, Op::App(_, arg) if matches!(facts[arg].value, Value::Function{..}))
                && summary.is_some_and(direct::Summary::may_send);
            has_choice |=
                matches!(op, Op::Branch(..)) && matches!(fact.value, Value::Function { .. });
            has_direct_call |=
                matches!(op, Op::App(..)) && matches!(blocks[pc].entry, Entry::Direct);
        }
        facts.push(fact);
    }
    if let Some(summaries) = summaries {
        joins.truncate(kept);
        let effects = matches!(analysis, Analysis::Effectful | Analysis::Multi);
        let choices =
            has_sending_call || (has_choice && (effects || analysis == Analysis::Selected));
        if choices
            || (has_direct_call
                && matches!(
                    analysis,
                    Analysis::Known | Analysis::Selected | Analysis::Effectful | Analysis::Multi
                ))
        {
            return known::Plan::build(
                source,
                blocks,
                &refs,
                &summaries,
                choices.then_some((joins, analysis)),
            );
        }
    }
    known::Plan::default()
}

// May sets share their last bit. It must never certify a send to
// one particular handler, even if two siblings land in the same bucket.
const OVERFLOW: usize = Keys::BITS as usize - 1;

fn may(slot: usize) -> Keys {
    1 << slot.min(OVERFLOW)
}

fn must(slot: usize) -> Keys {
    if slot < OVERFLOW { 1 << slot } else { 0 }
}

// Source handlers are shallow: without a local resumption a handler that
// certainly received a request before a callback cannot see that callback.
// 'sent' and 'before' are must facts. 'walls' and 'exposed' are may facts.
#[derive(Clone, Copy)]
struct Flow {
    sent: Keys,
    before: Keys,
    walls: Keys,
    exposed: Keys,
    resumes: bool,
}

impl Flow {
    const EMPTY: Self = Self {
        sent: 0,
        before: !0,
        walls: 0,
        exposed: 0,
        resumes: false,
    };

    fn then(self, next: Self) -> Self {
        Self {
            sent: self.sent | next.sent,
            before: self.before & (self.sent | next.before),
            walls: self.walls | next.walls,
            exposed: self.exposed | next.exposed,
            resumes: self.resumes || next.resumes,
        }
    }

    fn either(self, other: Self) -> Self {
        Self {
            sent: self.sent & other.sent,
            before: self.before & other.before,
            ..self.then(other)
        }
    }

    fn watch(self) -> Keys {
        if self.resumes {
            self.walls
        } else {
            self.exposed
        }
    }
}

#[derive(Clone, Copy, Default)]
enum Value {
    #[default]
    Unknown,
    Scalar,
    Function {
        sends: Option<Keys>,
        watches: Option<Keys>,
    },
}

fn union(a: Option<Keys>, b: Option<Keys>) -> Option<Keys> {
    Some(a? | b?)
}

impl Value {
    fn either(self, other: Self) -> Self {
        match (self, other) {
            (Self::Scalar, Self::Scalar) => Self::Scalar,
            (
                Self::Function {
                    sends: a,
                    watches: b,
                },
                Self::Function {
                    sends: c,
                    watches: d,
                },
            ) => Self::Function {
                sends: union(a, c),
                watches: union(b, d),
            },
            _ => Self::Unknown,
        }
    }
}

#[derive(Clone, Copy, Default)]
struct Facts {
    value: Value,
    // Evaluate with a scalar formal. None for any higher-order result,
    // handler or application, even those syntactically under a branch.
    sends: Option<Keys>,
    // Evaluate with a callable formal. None if the formal escapes or
    // any intervening code or resumed handler is unknown.
    receiver: Option<Flow>,
}

impl Facts {
    fn read(value: Value) -> Self {
        Self {
            value,
            sends: matches!(value, Value::Scalar).then_some(0),
            receiver: Some(Flow::EMPTY),
        }
    }
}

fn analyze(
    pc: usize,
    op: &Op,
    refs: &[Binding],
    fs: &[Facts],
    blocks: &[Block],
    joins: &mut [Join],
) -> Facts {
    use Op::*;
    let block = &blocks[pc];
    match *op {
        Lit(_) => Facts::read(Value::Scalar),
        Var(_) => match refs[pc] {
            Binding::Bound(i) => Facts::read(fs[i].value),
            Binding::Formal(_) => Facts {
                sends: Some(0),
                ..Facts::default()
            },
            Binding::Scalar => Facts::read(Value::Scalar),
            _ => Facts::read(Value::Unknown),
        },
        Lam(body) => Facts {
            value: Value::Function {
                sends: fs[body].sends,
                watches: fs[body].receiver.map(Flow::watch),
            },
            sends: None,
            receiver: (!matches!(refs[pc], Binding::Captures)).then_some(Flow::EMPTY),
        },
        Pair(x, y) if block.binary.is_some() => Facts {
            value: Value::Scalar,
            sends: union(fs[x].sends, fs[y].sends),
            receiver: fs[x].receiver.zip(fs[y].receiver).map(|(a, b)| a.then(b)),
        },
        Branch(c, x, y) => Facts {
            value: fs[x].value.either(fs[y].value),
            sends: union(fs[c].sends, union(fs[x].sends, fs[y].sends)),
            receiver: fs[c]
                .receiver
                .zip(fs[x].receiver)
                .zip(fs[y].receiver)
                .map(|((test, a), b)| test.then(a.either(b))),
        },
        Request(_, x) => {
            let Entry::Then { join, .. } = block.entry else {
                unreachable!()
            };
            let Action::Send { slot, .. } = joins[join].action else {
                unreachable!()
            };
            Facts {
                value: Value::Scalar,
                sends: fs[x].sends.map(|s| s | may(slot)),
                receiver: fs[x].receiver.map(|a| Flow {
                    sent: a.sent | must(slot),
                    ..a
                }),
            }
        }
        Handler(_, body, ret, arm) => {
            let Entry::Install { slot, .. } = block.entry else {
                unreachable!()
            };
            let bit = may(slot);
            let receiver = fs[body]
                .receiver
                .zip(fs[ret].receiver)
                .zip(fs[arm].receiver)
                .map(|((body, ret), arm)| {
                    let inner = body.then(ret.either(arm));
                    // A nested catch can abort the body or consume a send.
                    // Export no guarantees on its normal exit or first use.
                    Flow {
                        sent: 0,
                        before: 0,
                        walls: inner.walls | bit,
                        exposed: inner.exposed | (bit & !body.before),
                        resumes: inner.resumes,
                    }
                });
            Facts {
                receiver,
                ..Facts::default()
            }
        }
        App(f, arg) => {
            if let (
                Value::Function {
                    watches: Some(walls),
                    ..
                },
                Value::Function {
                    sends: Some(sends), ..
                },
            ) = (fs[f].value, fs[arg].value)
                && walls & sends == 0
            {
                let Entry::Then { join, .. } = block.entry else {
                    unreachable!()
                };
                joins[join].action = Action::Left(Finish::Unprotected, arg);
            }
            let receiver = fs[arg].receiver.and_then(|a| match refs[f] {
                Binding::Formal(_) if matches!(fs[arg].value, Value::Scalar) => {
                    Some(a.then(Flow {
                        before: 0,
                        ..Flow::EMPTY
                    }))
                }
                Binding::Resume(_) => Some(Flow { resumes: true, ..a }),
                _ => None,
            });
            Facts {
                receiver,
                ..Facts::default()
            }
        }
        _ => Facts::default(),
    }
}
