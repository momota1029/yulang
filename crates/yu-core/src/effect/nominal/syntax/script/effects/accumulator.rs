//! A fold can enter its body with one constructor and leave with
//! another. Declare the tag table before emitting the back edge. Make
//! captures only the chosen constructor's payload (CompoundAndMap.fold_snapshot).
use super::*;
use crate::{effect::nominal::Key, recursive::branch::handlers::Closing};

impl Driver<'_> {
    pub(super) fn enum_cases<'a>(&'a self, value: &'a Data) -> impl Iterator<Item = &'a Data> {
        let arms = match value {
            Data::Variant(slot, _) => self.effects.closures.get(&self.effects.origin(*slot)),
            _ => None,
        };
        arms.into_iter()
            .flat_map(|xs| xs.iter().map(|v| &v.body))
            .chain(matches!(value, Data::Symbol(..)).then_some(value))
    }

    // A nullary seed carries no representation for a type parameter.
    // Count unknown payloads across independent product fields. Once
    // a step exposes a new constructor, a sibling may acquire a layout
    // from a callback that runs only in that constructor's case arm.
    pub(in super::super) fn missing_choice_layouts(&self, value: &Data) -> usize {
        match value {
            Data::Tuple(xs) => xs.iter().map(|x| self.missing_choice_layouts(x)).sum(),
            Data::Record(_, fields) => fields
                .values()
                .map(|x| self.missing_choice_layouts(x))
                .sum(),
            Data::Symbol(..) | Data::Variant(..) => {
                let Some(Data::Symbol(Tag::Enum(k), _)) = self.enum_cases(value).next() else {
                    return 0;
                };
                (0..self.types.count(k.owner))
                    .filter(|&tag| {
                        let key = Key {
                            owner: k.owner,
                            tag,
                        };
                        self.types.unary(key)
                            && !self.enum_cases(value).any(
                                |x| matches!(x, Data::Symbol(Tag::Enum(i), Some(_)) if *i == key),
                            )
                    })
                    .count()
            }
            _ => 0,
        }
    }

    // Different recipes for one constructor can disagree on the
    // representation of a payload, even at a single product field.
    // Keep the product layout and give just that leaf its own packet.
    fn payload_slots(&mut self, samples: &[&Data], site: &Node) -> Check<Data> {
        let Some((&first, rest)) = samples.split_first() else {
            return Ok(Data::Pending(self.pending(lists::center(&[]))));
        };
        if rest.iter().any(|v| first.needs_choice(v)) {
            return Ok(self.vacant_any_cell());
        }
        Ok(match first {
            Data::Scalar(..) | Data::Inferred(..) => {
                let i = self.transfer_cell(lists::center(&[]));
                Data::Inferred(Expr::Read(i + 1), None)
            }
            Data::Pending(_) => Data::Pending(self.pending(lists::center(&[]))),
            Data::Symbol(Tag::Enum(_), _) | Data::Variant(..) => {
                self.choice_slots(samples, site)?
            }
            Data::Choice(_) => self.vacant_any_cell(),
            Data::Sequence(_) => Data::Sequence(self.list_slot(lists::center(&[]))),
            Data::Columns(xs) => Data::Columns(lists::Columns {
                shape: xs.shape.clone(),
                slots: xs
                    .iter()
                    .map(|_| self.list_slot(lists::center(&[])))
                    .collect(),
            }),
            Data::Tuple(xs) => Data::Tuple(
                (0..xs.len())
                    .map(|i| {
                        let column = samples
                            .iter()
                            .map(|v| match v {
                                Data::Tuple(row) => row.get(i).ok_or_else(|| mismatch(site)),
                                _ => Err(mismatch(site)),
                            })
                            .collect::<Check<Vec<_>>>()?;
                        self.payload_slots(&column, site)
                    })
                    .collect::<Check<_>>()?,
            ),
            Data::Record(owner, fields) => {
                let mut slots = Fields::with_capacity(fields.len());
                let mut keys: Vec<_> = fields.keys().collect();
                keys.sort_unstable();
                for k in keys {
                    let column = samples
                        .iter()
                        .map(|v| match v {
                            Data::Record(_, row) => row.get(k).ok_or_else(|| mismatch(site)),
                            _ => Err(mismatch(site)),
                        })
                        .collect::<Check<Vec<_>>>()?;
                    slots.insert(k.clone(), self.payload_slots(&column, site)?);
                }
                Data::Record(owner.clone(), Rc::new(slots))
            }
            _ => return Err(unsupported(site)),
        })
    }

    pub(in super::super) fn declare_choice(&mut self, seed: &Data, site: &Node) -> Check<Data> {
        // FoldChoice.tagged_private. A heterogeneous seed already owns
        // a captured packet. Keep the fold's writes in a separate slot.
        if matches!(seed, Data::Choice(_)) {
            return self.any_cell(seed.clone(), site);
        }
        if let Data::Variant(from, origin) = seed
            && self.data_tree(*from).is_some()
        {
            let to = self.copy_closure(*from, site)?;
            self.steps.push(Step::Set { to, from: *from });
            return Ok(Data::Variant(to, origin.clone()));
        }
        let slots = self.choice_slots(&[seed], site)?;
        self.write(&slots, seed.clone(), site)?;
        Ok(slots)
    }

    // Captured slots in a stored constructor are relative to its
    // recipe. Restore their original indices before inspecting a
    // nested choice, without executing any of the alternatives.
    pub(in super::super) fn choice_samples(&self, seed: &Data, site: &Node) -> Check<Vec<Data>> {
        match seed {
            Data::Variant(slot, _) => {
                let root = self.effects.origin(*slot);
                // Recursive tree layouts already have their own fixed point.
                if self.effects.trees.contains_key(&root) {
                    return Err(unsupported(site));
                }
                self.effects
                    .closures
                    .get(&root)
                    .ok_or_else(|| unsupported(site))?
                    .iter()
                    .map(|alt| self.choice_template(alt, site))
                    .collect()
            }
            _ => Ok(vec![seed.clone()]),
        }
    }

    fn choice_slots(&mut self, seeds: &[&Data], site: &Node) -> Check<Data> {
        let first = seeds.first().ok_or_else(|| unsupported(site))?;
        let Some(Data::Symbol(Tag::Enum(key), _)) = self.enum_cases(first).next() else {
            return Err(unsupported(site));
        };
        let owner = key.owner;
        let mut samples = Vec::new();
        let mut seen = std::collections::HashSet::new();
        for seed in seeds {
            // Multiple parent recipes may capture the same nested
            // table. Inspect its layout once, keeping all live arms.
            if let Data::Variant(from, _) = seed
                && !seen.insert(self.effects.origin(*from))
            {
                continue;
            }
            if !self.all_tags(seed, |t| matches!(t, Tag::Enum(k) if k.owner == owner)) {
                return Err(mismatch(site));
            }
            samples.extend(self.choice_samples(seed, site)?);
        }
        self.constructor_slots(owner, site, |d, key| {
            let payloads = samples
                .iter()
                .filter_map(|x| match x {
                    Data::Symbol(Tag::Enum(k), Some(arg)) if *k == key => Some(arg.as_ref()),
                    _ => None,
                })
                .collect::<Vec<_>>();
            d.payload_slots(&payloads, site)
        })
    }

    pub(in super::super) fn option_slots(&mut self, payload: Data, site: &Node) -> Check<Data> {
        let [just, _] = self.lib.option_tags().ok_or_else(|| unsupported(site))?;
        self.constructor_slots(just.owner, site, |_, key| {
            if key != just {
                return Err(mismatch(site));
            }
            Ok(payload.clone())
        })
    }

    fn constructor_slots(
        &mut self,
        owner: usize,
        site: &Node,
        mut argument: impl FnMut(&mut Self, Key) -> Check<Data>,
    ) -> Check<Data> {
        let mut cases = Vec::new();
        for tag in 0..self.types.count(owner) {
            let key = Key { owner, tag };
            let payload = self
                .types
                .unary(key)
                .then(|| argument(self, key))
                .transpose()?;
            let mut body = Data::Symbol(Tag::Enum(key), payload.map(Rc::new));
            let layout = Self::capture_layout(&mut body, site)?;
            let recipe = self.steps.len();
            self.emit_control(Control::Closing(Closing::Recipe { layout }));
            cases.push(escape::Alternative {
                tag: recipe,
                other: Vec::new(),
                body,
            });
        }
        let to = self.opaque(Kind::Closure);
        self.effects.closures.insert(to, cases.into());
        Ok(Data::Variant(to, None))
    }

    // A product update is simultaneous. Keep its old value even if
    // another field of that same product is about to be overwritten.
    pub(in super::super) fn freeze_choice(&mut self, value: &Data, site: &Node) -> Check<Data> {
        let port = self.port(value.clone(), site)?;
        let (Port::Variant(from) | Port::Choice(from)) = port else {
            return Err(mismatch(site));
        };
        let to = self.copy_closure(from, site)?;
        self.steps.push(Step::Set { to, from });
        Ok(if matches!(port, Port::Choice(_)) {
            Data::Choice(to)
        } else {
            Data::Variant(to, None)
        })
    }

    pub(in super::super) fn assign_choice(
        &mut self,
        to: usize,
        value: Data,
        site: &Node,
    ) -> Check<()> {
        if let Some(tree) = self.data_tree(to) {
            let Port::Variant(from) = tree.pack(self, value, site)? else {
                unreachable!()
            };
            if from != to {
                self.steps.push(Step::Set { to, from });
            }
            return Ok(());
        }
        if let Data::Variant(from, origin) = value {
            if self.effects.origin(from) == self.effects.origin(to) {
                if to != from {
                    self.steps.push(Step::Set { to, from });
                }
            } else {
                self.dispatch_variant(from, origin, site, |d, v| {
                    d.assign_choice(to, v, site)?;
                    Ok(Data::unit())
                })?;
            }
            return Ok(());
        }
        let Data::Symbol(Tag::Enum(key), arg) = value else {
            return Err(mismatch(site));
        };
        let alt = self
            .effects
            .closures
            .get(&self.effects.origin(to))
            .and_then(|arms| {
                arms.iter()
                    .find(|a| matches!(&a.body, Data::Symbol(Tag::Enum(k), _) if *k == key))
            })
            .ok_or_else(|| mismatch(site))?;
        let recipe = alt.tag;
        if !matches!(&self.steps[recipe], Step::Handler(op) if matches!(&**op, Control::Closing(Closing::Recipe { .. })))
        {
            return Err(unsupported(site));
        }
        let Data::Symbol(_, payload) = self.choice_template(alt, site)? else {
            return Err(mismatch(site));
        };
        match (payload, arg) {
            (None, None) => (),
            (Some(dst), Some(arg)) => self.write_joined(&dst, Rc::unwrap_or_clone(arg), site)?,
            _ => return Err(mismatch(site)),
        }
        self.emit_control(Control::Closing(Closing::Make { tag: recipe, to }));
        Ok(())
    }
}
