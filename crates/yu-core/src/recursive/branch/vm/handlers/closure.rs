//! Fresh.ScriptEscape. The address of Pack identifies both the code
//! alternative and the layout. A capture keeps no reference to an arm's
//! mutable registers. Unpack writes a fresh contiguous range on a hit.
use super::*;
mod file;
pub(super) mod server;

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
    // A packed array of immutable constructors. The compiler checks
    // its range before projecting a child (RecursiveTags.indexed).
    Index {
        array: usize,
        index: usize,
        to: usize,
    },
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
    // A recursive arm may call its current callback before creating
    // its successor. Declare the tag here, read the slots only at Make.
    Recipe {
        layout: Vec<Source>,
    },
    Make {
        tag: usize,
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

impl Drop for Closure {
    fn drop(&mut self) {
        // A discarded history can be arbitrarily deep, even if never
        // invoked. Leave shared parents to the remaining shots.
        let mut fields = std::mem::take(&mut self.fields).into_vec();
        while let Some(field) = fields.pop() {
            if let Slot::Closure(parent) = field
                && let Some(mut owned) = Rc::into_inner(parent)
            {
                fields.extend(std::mem::take(&mut owned.fields).into_vec());
            }
        }
    }
}

impl Closing {
    fn recipe(steps: &[Step], tag: usize) -> Option<&[Source]> {
        let Step::Handler(op) = steps.get(tag)? else {
            return None;
        };
        let Op::Closing(Self::Recipe { layout }) = op.as_ref() else {
            return None;
        };
        Some(layout)
    }

    pub(super) fn valid(
        &self,
        pc: usize,
        steps: &[Step],
        mask: &impl Fn(usize) -> Option<Union>,
        kind: &impl Fn(usize) -> Kind,
    ) -> bool {
        let closure = |i| kind(i) == Kind::Closure && mask(i).is_some();
        match self {
            Self::Index { array, index, to } => {
                closure(*array)
                    && closure(*to)
                    && kind(*index) == Kind::Scalar
                    && mask(*index) == Some(Union::atom(crate::interval::Base::Int))
            }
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
            Self::Recipe { layout } => layout
                .iter()
                .all(|s| matches!(s,Source::Cell(i) if mask(*i).is_some())),
            Self::Make { tag, to } => {
                *tag < pc && closure(*to) && Self::recipe(steps, *tag).is_some()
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
                    let Op::Closing(Self::Pack { layout, .. } | Self::Recipe { layout }) =
                        op.as_ref()
                    else {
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
        steps: &[Step],
        cells: &mut [Slot],
        choices: &mut Choices,
    ) -> Option<usize> {
        match self {
            Self::Index { array, index, to } => {
                let Slot::Closure(xs) = cells.get(*array)? else {
                    return None;
                };
                let super::super::Value::Num(i) = &cells.get(*index)?.atom()?.value else {
                    return None;
                };
                let Slot::Closure(v) = xs.fields.get(usize::try_from(i).ok()?)? else {
                    return None;
                };
                put(Some(*to), Some(Slot::Closure(v.clone())), cells, choices)?;
            }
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
            Self::Recipe { .. } => (),
            Self::Pack { to, .. } | Self::Make { to, .. } => {
                let (tag, layout) = match self {
                    Self::Pack { layout, .. } => (pc - 1, layout.as_slice()),
                    Self::Make { tag, .. } => (*tag, Self::recipe(steps, *tag)?),
                    _ => unreachable!(),
                };
                let fields = layout
                    .iter()
                    .map(|s| match *s {
                        Source::Cell(i) => cells.get(i).cloned(),
                        Source::Answer(owner) => runtime.answer(owner).map(Slot::Answer),
                    })
                    .collect::<Option<Box<[_]>>>()?;
                let value = Slot::Closure(Rc::new(Closure { tag, fields }));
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
