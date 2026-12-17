//! §3c.6. A reference selects the identity of one live binding. Keep
//! the possible destinations flat even after repeated conditional picks.
//! The selected identity is a scalar VM value, fixed before any update.
use super::*;
use std::{collections::BTreeMap, rc::Weak};

#[derive(Clone)]
pub(super) struct Reference {
    pub(super) selected: Expr,
    targets: BTreeMap<usize, Rc<Location>>,
}

struct Location {
    owner: Weak<()>,
    slots: Data,
}

fn tag(id: usize) -> Expr {
    Expr::Literal(Value::Num(id.into()))
}

// Both spellings address the same binding. Bare names remain separate.
pub(super) fn key(id: &Node) -> Option<String> {
    let t = tokens(id).next()?;
    t.text().strip_prefix('&').map(|s| format!("${s}"))
}

// This owner is created only by the standard reference constructor.
// The tag cannot be obtained by qualifying a user-written declaration.
// Public type names come from the graph's Nominal::Reference, not this tag.
const OWNER: &str = "\0std::prelude::ref";

impl Data {
    pub(super) fn is_reference(&self) -> bool {
        matches!(self, Data::Cell(_)) || matches!(self,Data::Record(Some(name),_) if name == OWNER)
    }

    // Inspect slot types without invoking a user-defined run or taking
    // a snapshot. The graph checks the private run of a non-local ref.
    pub(super) fn check_reference(mut self, base: Base, site: &Node) -> Check<Self> {
        match &mut self {
            Self::Cell(place) => {
                for loc in place.targets.values() {
                    if loc.get(site)?.upper_tag() != Some(base) {
                        return Err(mismatch(site));
                    }
                }
            }
            Self::Record(Some(owner), fields) if owner == OWNER => {
                let run = Rc::make_mut(fields)
                    .get_mut("run")
                    .ok_or_else(|| mismatch(site))?;
                if let Self::CheckedRun(previous, _) = run {
                    if *previous != base {
                        return Err(mismatch(site));
                    }
                } else {
                    *run = Self::CheckedRun(base, Rc::new(run.clone()));
                }
            }
            _ => return Err(mismatch(site)),
        }
        Ok(self)
    }

    pub(super) fn reference_run(&self) -> Option<Data> {
        let Data::Record(Some(owner), fields) = self else {
            return None;
        };
        if owner != OWNER {
            return None;
        }
        fields.get("run").cloned()
    }
}

pub(super) fn unit(value: Data, site: &Node) -> Check<Data> {
    match value {
        Data::Never(_) => Ok(value),
        Data::Tuple(ref items) if items.is_empty() => Ok(value),
        _ => Err(mismatch(site)),
    }
}

pub(super) fn from_record(value: Data, site: &Node) -> Check<Data> {
    let Data::Record(None, fields) = value else {
        return Err(mismatch(site));
    };
    if fields.len() != 1 || !fields.get("run").is_some_and(Data::callable) {
        return Err(mismatch(site));
    }
    Ok(Data::Record(Some(OWNER.into()), fields))
}

impl Driver<'_> {
    // A custom run may offer an int at a float center. Materialize the
    // conversion on every crossing, including the first nonlocal return.
    pub(super) fn reference_value(&mut self, value: Data, base: Base, site: &Node) -> Check<Data> {
        let value = self.scalar_input(value, site);
        match value {
            Data::Never(_) => Ok(value),
            Data::Scalar(actual, _) if actual == base => Ok(value),
            Data::Scalar(actual, e) if actual.below(base) => {
                Ok(self.store(base, Expr::Ascribe(Union::atom(base), Box::new(e))))
            }
            _ => Ok(self.store(base, value.require(base, site)?)),
        }
    }

    pub(super) fn read_reference(&mut self, env: &Env, v: &Data, site: &Node) -> Check<Data> {
        if let Data::Cell(cell) = v {
            return self.read_cell(cell, site);
        }
        let run = v.reference_run().ok_or_else(|| mismatch(site))?;
        // §4.6. The first call exits the lexical sub before run can
        // store the returned value. Only normal fallthrough aborts.
        let id = self.open();
        let result = self.supply(env, run, Data::ReadFirst(id), site)?;
        if !matches!(unit(result, site)?, Data::Never(_)) {
            let message = Expr::Literal(Value::Text(
                "ref.get: run returned without calling the callback".into(),
            ));
            self.push(Expr::Abort(Box::new(message)), Event::Private);
        }
        self.close(id, Data::Never(None), site)
    }

    fn cell_snapshot(&mut self, value: &Data, site: &Node) -> Check<Data> {
        if value.callable() {
            self.snapshot_function(value, site)
        } else {
            self.snapshot(value, site)
        }
    }

    pub(super) fn cell(&mut self, value: &Data, site: &Node) -> Check<Data> {
        let owner = Rc::downgrade(&self.region);
        // Allocate the solved row width before the first read, even
        // when no iteration executes. A computed list keeps its slots.
        let slots = if let Data::Sequence(i) = value
            && self.general_empty(*i)
            && let Some(shape) = self.column_plans.get(site)
        {
            let columns = self.empty_columns(shape.clone());
            self.snapshot(&columns, site)?
        } else {
            self.cell_snapshot(value, site)?
        };
        let id = self.next_cell;
        self.next_cell += 1;
        Ok(Data::Cell(Rc::new(Reference {
            selected: tag(id),
            targets: BTreeMap::from([(id, Rc::new(Location { owner, slots }))]),
        })))
    }

    pub(super) fn pick(&mut self, branch: usize, yes: Rc<Reference>, no: Rc<Reference>) -> Data {
        if Rc::ptr_eq(&yes, &no) {
            return Data::Cell(yes);
        }
        let Step::Unless { test, .. } = self.steps[branch] else {
            unreachable!()
        };
        let selected = self.push(
            Expr::Branch(
                Box::new(Expr::Read(test + 1)),
                Box::new(yes.selected.clone()),
                Box::new(no.selected.clone()),
            ),
            Event::Private,
        );
        let mut targets = yes.targets.clone();
        targets.extend(no.targets.iter().map(|(&k, v)| (k, v.clone())));
        Data::Cell(Rc::new(Reference { selected, targets }))
    }

    fn selected(&mut self, place: &Reference, key: usize, site: &Node) -> Check<usize> {
        let test = self.store(
            Base::Bool,
            Expr::Binary(Op::Eq, Box::new(place.selected.clone()), Box::new(tag(key))),
        );
        self.unless(test, site)
    }

    pub(super) fn read_cell(&mut self, place: &Reference, site: &Node) -> Check<Data> {
        let mut slots = place.targets.iter();
        let (_, first) = slots.next().expect("a reference has a target");
        let mut result = self.cell_snapshot(first.get(site)?, site)?;
        for (&key, loc) in slots {
            let branch = self.selected(place, key, site)?;
            let value = self.cell_snapshot(loc.get(site)?, site)?;
            self.patch(branch);
            result = self.merge(branch, value, result, site)?;
        }
        Ok(result)
    }

    fn write_cell(&mut self, dst: &Data, rhs: Data, site: &Node) -> Check<()> {
        match dst {
            Data::Closure(to) if rhs.callable() => self.write_function(*to, rhs, site),
            _ => self.write(dst, rhs, site),
        }
    }

    pub(super) fn update(
        &mut self,
        place: &Reference,
        index: Option<Expr>,
        rhs: Data,
        site: &Node,
    ) -> Check<()> {
        for (&key, loc) in &place.targets {
            let mut dst = loc.get(site)?;
            if let Some(i) = &index {
                if let seq @ (Data::Sequence(_) | Data::Columns(_)) = self.list_input(dst.clone()) {
                    let branch = if place.targets.len() > 1 {
                        Some(self.selected(place, key, site)?)
                    } else {
                        None
                    };
                    match (seq, &rhs) {
                        (Data::Sequence(xs), v) => {
                            self.list_update(xs, i.clone(), v.clone(), site)?
                        }
                        (Data::Columns(cols), v) => {
                            let row = cols.flatten(v).ok_or_else(|| mismatch(site))?;
                            let index = self.slot(i.clone());
                            for (&xs, v) in cols.iter().zip(row) {
                                self.list_update(xs, Expr::Read(index + 1), v, site)?;
                            }
                        }
                        _ => return Err(mismatch(site)),
                    }
                    if let Some(id) = branch {
                        self.patch(id);
                    }
                    continue;
                }
                let Data::List(items) = dst else {
                    return Err(mismatch(site));
                };
                let Expr::Literal(Value::Num(pos)) = i else {
                    return Err(unsupported(site));
                };
                let i = usize::try_from(pos).map_err(|_| unsupported(site))?;
                dst = items.get(i).ok_or_else(|| unsupported(site))?;
            }
            if place.targets.len() == 1 {
                return self.write_cell(dst, rhs, site);
            }
            let branch = self.selected(place, key, site)?;
            self.write_cell(dst, rhs.clone(), site)?;
            self.patch(branch);
        }
        Ok(())
    }
}

impl Location {
    fn get(&self, site: &Node) -> Check<&Data> {
        // Block handlers are live for the enclosing elaboration only.
        // Passing an alias through an intervening call does not rebind it.
        self.owner
            .upgrade()
            .ok_or_else(|| error(site, Cause::UnhandledReference))?;
        Ok(&self.slots)
    }
}
