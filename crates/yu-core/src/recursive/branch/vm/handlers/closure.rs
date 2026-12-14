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
    Queue(usize, usize),
    Queued(usize, usize),
}

#[derive(Clone, Copy, Hash, PartialEq, Eq)]
pub(crate) enum Source {
    Cell(usize),
    Answer(usize),
}

#[derive(Clone)]
pub(crate) enum Closing {
    // Entries are packed before the action. Reinstallation changes
    // the selected permission history without copying its captures.
    Select {
        from: usize,
        cases: Rc<[(usize, usize)]>,
        to: usize,
    },
    // Forward to code for alternatives discovered at the recursive join.
    Route {
        from: usize,
        tags: Vec<usize>,
        target: usize,
    },
    Pack {
        layout: Vec<Source>,
        to: usize,
    },
    Open {
        from: usize,
        tag: usize,
        other: Vec<usize>,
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
            Self::Select { from, cases, to } => {
                closure(*from)
                    && closure(*to)
                    && !cases.is_empty()
                    && cases.windows(2).all(|w| w[0].0 < w[1].0)
                    && cases.iter().all(|&(tag, slot)| {
                        tag < pc
                            && closure(slot)
                            && matches!(steps.get(tag), Some(Step::Handler(c))
                                if matches!(c.as_ref(),Op::Closing(Self::Pack{..})))
                    })
            }
            Self::Route { from, tags, target } => {
                closure(*from)
                    && pc < *target
                    && *target < steps.len()
                    && tags.is_sorted()
                    && tags.iter().all(|&t| {
                        matches!(steps.get(t),Some(Step::Handler(c))
                            if matches!(c.as_ref(),Op::Closing(Self::Pack{..})))
                    })
            }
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
                other,
                first,
                hit,
            } => {
                let layout_at = |tag: usize| {
                    let Step::Handler(op) = steps.get(tag)? else {
                        return None;
                    };
                    let Op::Closing(Self::Pack { layout, .. }) = op.as_ref() else {
                        return None;
                    };
                    Some(layout.as_slice())
                };
                let Some(fields) = layout_at(*tag) else {
                    return false;
                };
                let compatible = |layout: &[Source]| {
                    layout.len() == fields.len()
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
                };
                closure(*from)
                    && *tag < pc
                    && hit.is_none_or(|i| {
                        kind(i) == Kind::Scalar
                            && mask(i) == Some(Union::atom(crate::interval::Base::Bool))
                    })
                    && compatible(fields)
                    && other.is_sorted()
                    && other.iter().all(|&t| layout_at(t).is_some_and(compatible))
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
            Self::Select { from, cases, to } => {
                let Slot::Closure(current) = cells.get(*from)? else {
                    return None;
                };
                let index = cases.binary_search_by_key(&current.tag, |p| p.0).ok()?;
                let Slot::Closure(selected) = cells.get(cases[index].1)? else {
                    return None;
                };
                put(
                    Some(*to),
                    Some(Slot::Closure(selected.clone())),
                    cells,
                    choices,
                )?;
            }
            Self::Route { from, tags, target } => {
                let Slot::Closure(c) = cells.get(*from)? else {
                    return None;
                };
                if tags.binary_search(&c.tag).is_ok() {
                    return Some(*target);
                }
            }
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
                other,
                first,
                hit,
            } => {
                let Slot::Closure(c) = cells.get(*from)?.clone() else {
                    return None;
                };
                let ok = *tag == c.tag || other.binary_search(&c.tag).is_ok();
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
