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

impl Driver<'_> {
    pub(super) fn cell(&mut self, value: &Data, site: &Node) -> Check<Data> {
        let owner = Rc::downgrade(&self.region);
        let slots = self.snapshot(value, site)?;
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
        let mut result = self.snapshot(first.get(site)?, site)?;
        for (&key, loc) in slots {
            let branch = self.selected(place, key, site)?;
            let value = self.snapshot(loc.get(site)?, site)?;
            self.patch(branch);
            result = self.merge(branch, value, result, site)?;
        }
        Ok(result)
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
                                self.list_update(xs, Expr::Read(index + 1), v.clone(), site)?;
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
                return self.write(dst, rhs, site);
            }
            let branch = self.selected(place, key, site)?;
            self.write(dst, rhs.clone(), site)?;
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
