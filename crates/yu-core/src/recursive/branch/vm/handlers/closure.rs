//! Fresh.ScriptEscape. The address of Pack identifies both the code
//! alternative and the layout. A capture keeps no reference to an arm's
//! mutable registers. Unpack writes a fresh contiguous range on a hit.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Kind {
    Scalar,
    List,
    Closure,
    Answer(usize),
}

#[derive(Clone, Copy, Hash, PartialEq, Eq)]
pub(crate) enum Source {
    Cell(usize),
    Answer(usize),
}

#[derive(Clone)]
pub(crate) enum Closing {
    Pack {
        layout: Vec<Source>,
        to: usize,
    },
    Open {
        from: usize,
        tag: usize,
        first: usize,
        hit: Option<usize>,
    },
}

pub(in super::super) struct Closure {
    tag: usize,
    fields: Box<[Slot]>,
}

impl Closing {
    pub(super) fn valid(
        &self,
        pc: usize,
        steps: &[Step],
        mask: &impl Fn(usize) -> Option<Union>,
        kind: &impl Fn(usize) -> Kind,
    ) -> bool {
        let closure = |i| kind(i) == Kind::Closure && mask(i).is_some();
        match self {
            Self::Pack { layout, to } => {
                closure(*to)
                    && layout.iter().all(|s| match *s {
                        Source::Cell(i) => mask(i).is_some(),
                        Source::Answer(id) => {
                            table(steps, id).is_some_and(|h| id < pc && pc < h.after)
                        }
                    })
            }
            Self::Open {
                from,
                tag,
                first,
                hit,
            } => {
                let Some(Step::Handler(op)) = steps.get(*tag) else {
                    return false;
                };
                let Op::Closing(Self::Pack { layout, .. }) = op.as_ref() else {
                    return false;
                };
                closure(*from)
                    && *tag < pc
                    && hit.is_none_or(|i| {
                        kind(i) == Kind::Scalar
                            && mask(i) == Some(Union::atom(crate::interval::Base::Bool))
                    })
                    && layout.iter().enumerate().all(|(n, s)| {
                        let Some(to) = first.checked_add(n) else {
                            return false;
                        };
                        match *s {
                            Source::Cell(i) => {
                                kind(i) == kind(to)
                                    && mask(i).zip(mask(to)).is_some_and(|(x, y)| x.subset(y))
                            }
                            Source::Answer(id) => {
                                kind(to) == Kind::Answer(id) && mask(to).is_some()
                            }
                        }
                    })
            }
        }
    }

    pub(super) fn execute(
        &self,
        runtime: &Runtime,
        pc: usize,
        cells: &mut [Slot],
        choices: &mut Choices,
    ) -> Option<usize> {
        match self {
            Self::Pack { layout, to } => {
                let fields = layout
                    .iter()
                    .map(|s| match *s {
                        Source::Cell(i) => cells.get(i).cloned(),
                        Source::Answer(owner) => runtime.answer(owner).map(Slot::Answer),
                    })
                    .collect::<Option<Box<[_]>>>()?;
                let value = Slot::Closure(Rc::new(Closure {
                    tag: pc - 1,
                    fields,
                }));
                put(Some(*to), Some(value), cells, choices)?;
            }
            Self::Open {
                from,
                tag,
                first,
                hit,
            } => {
                let Slot::Closure(c) = cells.get(*from)?.clone() else {
                    return None;
                };
                let ok = *tag == c.tag;
                if let Some(flag) = hit {
                    put(
                        Some(*flag),
                        Some(Slot::scalar(super::super::Value::Bit(ok))),
                        cells,
                        choices,
                    )?;
                } else if !ok {
                    return None;
                }
                if ok {
                    for (n, field) in c.fields.iter().enumerate() {
                        put(Some(first + n), Some(field.clone()), cells, choices)?;
                    }
                }
            }
        }
        Some(pc)
    }
}
