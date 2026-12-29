//! Fresh.ScriptEscape. The address of Pack identifies both the code
//! alternative and the layout. A capture keeps no reference to an arm's
//! mutable registers. Unpack writes a fresh contiguous range on a hit.
use super::*;
use crate::effect::call::Permission;
mod children;
mod file;
pub(super) mod float_rows;
pub(super) mod hdf5;
pub(super) mod json;
pub(super) mod read_stream;
pub(super) mod server;
pub(super) mod system;

#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(
    all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) enum Kind {
    Scalar,
    List,
    Closure,
    Answer(usize),
    Queue(usize, usize),
    Queued(usize, usize),
}

#[derive(Clone, Copy, Hash, PartialEq, Eq)]
#[cfg_attr(
    all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) enum Source {
    Cell(usize),
    Answer(usize),
}

#[derive(Clone)]
#[cfg_attr(
    all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) enum Closing {
    Json(
        #[cfg_attr(
            all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
            serde(with = "crate::recursive::branch::vm::print_skip")
        )]
        Box<json::JsonCall>,
    ),
    // Two half-open slices [lo, hi) of the same element table.
    AppendChildren {
        parts: [[usize; 3]; 2],
        to: usize,
    },
    // A list of tagged values. Construction pushes one already
    // evaluated element at a time. Replacement takes a checked offset.
    EmptyItems {
        to: usize,
    },
    StoreItem {
        array: usize,
        index: Option<usize>,
        from: usize,
    },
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
        grant: Option<Rc<Permission>>,
        tail_owner: Option<usize>,
        #[cfg(test)]
        #[cfg_attr(
            all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
            serde(skip)
        )]
        sample: Option<observations::SelectTrace>,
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
    fields: Fields,
}

enum Fields {
    Pack(Box<[Slot]>),
    Items(Vec<Slot>),
    Joined(Box<children::Join>),
    Moved(Box<Transfer>),
}

struct Transfer {
    packed: Rc<Closure>,
    previous: Rc<Closure>,
    grant: Rc<Permission>,
    // A tail jump makes no new frame. Retain only the identity of the
    // activation that was already current, never its saved caller data.
    tail: Option<std::rc::Weak<[Slot]>>,
}

impl std::ops::Deref for Fields {
    type Target = [Slot];

    fn deref(&self) -> &[Slot] {
        match self {
            Self::Pack(fields) => fields,
            Self::Items(items) => items,
            // Physical captures of an internal link. Child lookups
            // use array_item, never the layout of the node itself.
            Self::Joined(link) => &link.children,
            Self::Moved(transfer) => &transfer.packed.fields,
        }
    }
}

impl Fields {
    fn take(&mut self) -> Vec<Slot> {
        match std::mem::replace(self, Self::Pack(Box::default())) {
            Self::Pack(fields) => fields.into_vec(),
            Self::Items(items) => items,
            Self::Joined(link) => link.take(),
            Self::Moved(t) => vec![Slot::Closure(t.previous), Slot::Closure(t.packed)],
        }
    }
}

impl Closure {
    pub(super) fn tail_installation(&self, saved: &Snapshot) -> Option<bool> {
        let Fields::Moved(step) = &self.fields else {
            return None;
        };
        let stamp = step.tail.as_ref()?;
        Some(stamp.ptr_eq(&Rc::downgrade(&saved.data)))
    }

    // A callback may lose different parents in different recursive calls.
    // Follow only changes of state, preserving the earliest denial per key.
    pub(super) fn installation(self: &Rc<Self>, parent: u64) -> Rc<Self> {
        let mut at = self;
        let mut first = self;
        while let Fields::Moved(step) = &at.fields {
            if !step.grant.allows(parent) {
                first = at;
            }
            at = &step.previous;
        }
        first.clone()
    }
}

#[cfg(test)]
impl Closure {
    pub(super) fn tag(&self) -> usize {
        self.tag
    }

    pub(super) fn transfer(&self) -> Option<(&Rc<Closure>, &Permission, Option<*const ()>)> {
        match &self.fields {
            Fields::Pack(_) | Fields::Items(_) | Fields::Joined(_) => None,
            Fields::Moved(t) => Some((
                &t.previous,
                &t.grant,
                t.tail.as_ref().map(|w| w.as_ptr().cast()),
            )),
        }
    }
}

impl Drop for Closure {
    fn drop(&mut self) {
        // A discarded history can be arbitrarily deep, even if never
        // invoked. Leave shared parents to the remaining shots.
        let mut fields = self.fields.take();
        while let Some(field) = fields.pop() {
            if let Slot::Closure(parent) = field
                && let Some(mut owned) = Rc::into_inner(parent)
            {
                fields.extend(owned.fields.take());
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
            Self::Json(call) => call.valid(pc, steps, mask, kind),
            Self::EmptyItems { to } => closure(*to),
            Self::StoreItem { array, index, from } => {
                closure(*array)
                    && closure(*from)
                    && index.is_none_or(|i| {
                        kind(i) == Kind::Scalar
                            && mask(i) == Some(Union::atom(crate::interval::Base::Int))
                    })
            }
            Self::AppendChildren { parts, to } => {
                closure(*to)
                    && parts.iter().all(|&[array, lo, hi]| {
                        closure(array)
                            && [lo, hi].into_iter().all(|i| {
                                kind(i) == Kind::Scalar
                                    && mask(i) == Some(Union::atom(crate::interval::Base::Int))
                            })
                    })
            }
            Self::Index { array, index, to } => {
                closure(*array)
                    && closure(*to)
                    && kind(*index) == Kind::Scalar
                    && mask(*index) == Some(Union::atom(crate::interval::Base::Int))
            }
            Self::Select {
                from,
                cases,
                to,
                grant,
                tail_owner,
                ..
            } => {
                closure(*from)
                    && closure(*to)
                    && tail_owner.is_none_or(|id| id < pc && grant.is_some())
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
            Self::EmptyItems { to } => {
                let out = Rc::new(Closure {
                    tag: pc - 1,
                    fields: Fields::Items(Vec::new()),
                });
                put(Some(*to), Some(Slot::Closure(out)), cells, choices)?;
            }
            Self::StoreItem { array, index, from } => {
                let Slot::Closure(value) = cells.get(*from)?.clone() else {
                    return None;
                };
                let offset = match index {
                    Some(i) => {
                        let super::super::Value::Num(n) = &cells.get(*i)?.atom()?.value else {
                            return None;
                        };
                        Some(usize::try_from(n).ok()?)
                    }
                    None => None,
                };
                // Register the old handle with every live continuation
                // before testing uniqueness. Saved reads keep their slots.
                let Slot::Closure(xs) = choices.destination(cells, *array)? else {
                    return None;
                };
                if Rc::get_mut(xs).is_none() {
                    let Fields::Items(items) = &xs.fields else {
                        return None;
                    };
                    *xs = Rc::new(Closure {
                        tag: xs.tag,
                        fields: Fields::Items(items.clone()),
                    });
                }
                let Fields::Items(items) = &mut Rc::get_mut(xs)?.fields else {
                    return None;
                };
                if let Some(i) = offset {
                    *items.get_mut(i)? = Slot::Closure(value);
                } else {
                    items.push(Slot::Closure(value));
                }
            }
            Self::Json(call) => {
                let out = call.run(pc, cells.get(call.from)?)?;
                put(Some(call.to), Some(out), cells, choices)?;
            }
            Self::AppendChildren { parts, to } => {
                let out = children::append(cells, pc - 1, *parts)?;
                put(Some(*to), Some(Slot::Closure(out)), cells, choices)?;
            }
            Self::Index { array, index, to } => {
                let Slot::Closure(xs) = cells.get(*array)? else {
                    return None;
                };
                let super::super::Value::Num(i) = &cells.get(*index)?.atom()?.value else {
                    return None;
                };
                let Slot::Closure(v) = xs.array_item(usize::try_from(i).ok()?)? else {
                    return None;
                };
                put(Some(*to), Some(Slot::Closure(v.clone())), cells, choices)?;
            }
            Self::Select {
                from,
                cases,
                to,
                grant,
                tail_owner,
                #[cfg(test)]
                sample,
            } => {
                let Slot::Closure(current) = cells.get(*from)? else {
                    return None;
                };
                let index = cases.binary_search_by_key(&current.tag, |p| p.0).ok()?;
                let Slot::Closure(selected) = cells.get(cases[index].1)? else {
                    return None;
                };
                let result = match grant {
                    None => selected.clone(),
                    Some(_) if current.tag == selected.tag => current.clone(),
                    Some(grant) => Rc::new(Closure {
                        tag: selected.tag,
                        fields: Fields::Moved(Box::new(Transfer {
                            packed: selected.clone(),
                            previous: current.clone(),
                            grant: grant.clone(),
                            tail: tail_owner.and_then(|owner| {
                                runtime.frames.frames().find_map(|frame| {
                                    if frame.owner != owner {
                                        return None;
                                    }
                                    let (_, saved) = frame.back.as_ref()?.caller.as_ref()?;
                                    Some(Rc::downgrade(&saved.main.data))
                                })
                            }),
                        })),
                    }),
                };
                #[cfg(test)]
                if let Some(s) = sample {
                    let window = runtime
                        .frames
                        .frames()
                        .filter(|f| Some(f.owner) == *tail_owner)
                        .filter_map(|f| f.back.as_ref()?.caller.as_ref())
                        .map(|(_, body)| Rc::as_ptr(&body.main.data).cast())
                        .next();
                    s.sample(current, &result, window);
                }
                put(Some(*to), Some(Slot::Closure(result)), cells, choices)?;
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
                // The fallible iterator has a zero lower bound. Reserve the
                // checked arity up front to avoid growing and shrinking packs.
                let mut fields = Vec::with_capacity(layout.len());
                for source in layout {
                    fields.push(match *source {
                        Source::Cell(i) => cells.get(i).cloned(),
                        Source::Answer(owner) => runtime.answer(owner).map(Slot::Answer),
                    }?);
                }
                let value = Slot::Closure(Rc::new(Closure {
                    tag,
                    fields: Fields::Pack(fields.into_boxed_slice()),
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
