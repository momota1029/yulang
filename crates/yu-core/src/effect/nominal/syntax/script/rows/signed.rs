//! Concrete instances of a solved open signature. The solver itself
//! works on row variables, so it never enumerates an actual callback row.
use super::*;
use crate::effect::{Mark, infer::Row};

/// The rows visible on the inside of the fresh boundary, and the rows
/// released by each successive application in the caller.
#[derive(Debug)]
pub struct Activation {
    pub protected: Vec<Row>,
    pub steps: Vec<Row>,
}

impl Scheme {
    /// Substitute ordinary functions' own rows in callback parameter
    /// order. Supply one argument computation row for each curried
    /// stage to activate. A partial application doesn't run later stages.
    pub fn activate(&self, callbacks: &[Row], arguments: &[Row]) -> Option<Activation> {
        self.activate_with(callbacks, arguments, |_, _| true)
    }

    /// Like activate, allowing a callback to consume an argument
    /// computation. The predicate receives the consuming callback index
    /// and an exposed input request. It says whether that request can
    /// reach the result, including through a shallow resumption.
    /// Protected requests and the consumer's own row bypass this test.
    pub fn activate_with(
        &self,
        callbacks: &[Row],
        arguments: &[Row],
        forwards: impl Fn(usize, &Mark) -> bool,
    ) -> Option<Activation> {
        self.activate_routes(callbacks, arguments, |_| true, forwards)
    }

    /// Instantiate a callback whose result need not use its input.
    /// `uses(i)` tests whether the computation can reach the result
    /// at all. Only a reachable and exposed request is passed to
    /// `forwards` for operation-specific subtraction. Neither test
    /// applies to the callback's own emissions.
    pub fn activate_routes(
        &self,
        callbacks: &[Row],
        arguments: &[Row],
        uses: impl Fn(usize) -> bool,
        forwards: impl Fn(usize, &Mark) -> bool,
    ) -> Option<Activation> {
        let mut formals = HashMap::new();
        self.ty.formals(&mut formals);
        if formals.len() != callbacks.len() {
            return None;
        }
        let reaches =
            |plan: &Plan, m: &Mark, #[cfg(test)] trace: &mut computation::observations::Search| {
                #[cfg(test)]
                let mut order = Vec::new();
                let hit = plan.survives(
                    m,
                    |id, exposed| {
                        let i = formals[&id].0;
                        let used = uses(i);
                        let pass = used && (!exposed || forwards(i, m));
                        #[cfg(test)]
                        trace.consumer(id, used, exposed && pass);
                        pass
                    },
                    |_i| {
                        #[cfg(test)]
                        order.push(_i);
                    },
                );
                #[cfg(test)]
                {
                    trace.order = order;
                    trace.decision(plan, m, hit);
                }
                hit
            };
        #[cfg(test)]
        let inputs = std::cell::RefCell::new(HashMap::new());
        let protect = |m: &Mark, mask: &Permission| {
            let inner = m.protect(mask.allows(m.parent));
            #[cfg(test)]
            inputs.borrow_mut().insert(inner.clone(), m.clone());
            inner
        };
        let mut protected = vec![Row::new(); callbacks.len()];
        for &(i, mask) in formals.values() {
            protected[i].extend(callbacks[i].iter().map(|m| protect(m, mask)));
        }
        let extend = |atoms: &[Atom], actions: &HashMap<Id, (Row, &Permission)>, now: &mut Row| {
            for atom in atoms {
                match atom {
                    Atom::Import(..) => return None,
                    Atom::Return(id, _, removed, plan) => {
                        // A strict activation also runs a forwarded value.
                        // The public upper bound never authorizes a catch.
                        let (marks, mask) = if let Some((marks, mask)) = actions.get(id) {
                            (marks, *mask)
                        } else {
                            let &(i, mask) = formals.get(id)?;
                            (&protected[i], mask)
                        };
                        for m in marks {
                            #[cfg(test)]
                            let mut trace = computation::observations::Search::default();
                            let search = m
                                .visible()
                                .then(|| removed.binary_search(&(m.parent, m.op)).is_ok());
                            let survived = if search == Some(true) {
                                None
                            } else {
                                plan.as_ref().map(|p| {
                                    reaches(
                                        p,
                                        m,
                                        #[cfg(test)]
                                        &mut trace,
                                    )
                                })
                            };
                            let emitted = if search == Some(true) || survived == Some(false) {
                                None
                            } else {
                                Some(m.release(mask.allows(m.parent))?)
                            };
                            #[cfg(test)]
                            trace.atom(
                                mask,
                                (&inputs.borrow()[m], m),
                                removed,
                                plan.as_deref(),
                                (search, survived),
                                emitted.as_ref(),
                            );
                            if let Some(m) = emitted {
                                now.insert(m);
                            }
                        }
                    }
                    Atom::Op(op, plan) => {
                        let mark = Mark {
                            parent: op.parent,
                            op: op.op,
                            weight: Vec::new(),
                        };
                        if plan.as_ref().is_none_or(|p| {
                            reaches(
                                p,
                                &mark,
                                #[cfg(test)]
                                &mut Default::default(),
                            )
                        }) {
                            now.insert(mark);
                        }
                    }
                }
            }
            Some(())
        };
        let mut steps = Vec::new();
        let mut actions = HashMap::new();
        let mut ty = &self.ty;
        for arg in arguments {
            let Ty::Arrow(_, row, result) = ty else {
                return None;
            };
            for (id, grant) in &row.arguments {
                let mask = &grant.permission;
                let marks: Row = arg.iter().map(|m| protect(m, mask)).collect();
                actions.insert(*id, (marks, mask));
            }
            let mut now = if row.arguments.is_empty() {
                arg.clone()
            } else {
                Row::new()
            };
            extend(&row.result, &actions, &mut now)?;
            steps.push(now);
            ty = result;
        }
        for check in &self.pure_rows {
            let mut actual = Row::new();
            extend(&check.actual, &actions, &mut actual)?;
            if actual.iter().any(|m| {
                !m.weight.is_empty()
                    || !check
                        .stored
                        .as_ref()
                        .is_some_and(|keys| keys.contains(&(m.parent, m.op)))
            }) {
                return None;
            }
        }
        Some(Activation { protected, steps })
    }
}

impl Plan {
    fn survives(
        &self,
        mark: &Mark,
        mut passes: impl FnMut(Id, bool) -> bool,
        visit: impl FnMut(Id),
    ) -> bool {
        let exposed = mark.visible();
        self.search(
            |operation| match operation {
                Transfer::Copy => true,
                Transfer::Remove(keys) => !exposed || !keys.contains(&(mark.parent, mark.op)),
                Transfer::Consume(consumer, mask) => {
                    passes(*consumer, exposed && mask.allows(mark.parent))
                }
            },
            visit,
        )
    }
}

impl Ty {
    fn formals<'a>(&'a self, vars: &mut HashMap<Id, (usize, &'a Permission)>) {
        if let Self::List(_, item, _, _) | Self::Enum(_, item) = self {
            item.formals(vars);
        }
        if let Self::Union(parts) = self {
            for part in parts {
                part.formals(vars);
            }
        }
        if let Self::Product(fields, _) = self {
            for item in fields.values() {
                item.formals(vars);
            }
        }
        if let Self::Arrow(a, row, b) = self {
            a.formals(vars);
            for atom in &row.result {
                if let Atom::Import(i, grant, _) = atom {
                    let fresh = vars.len();
                    vars.entry(*i).or_insert((fresh, &grant.permission));
                }
            }
            b.formals(vars);
        }
    }
}
