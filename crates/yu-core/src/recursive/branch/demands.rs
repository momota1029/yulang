//! §6.3. Feed the column equalities of Fresh.RoleDemand.Scope into
//! the same interval system that checks recursive calls and signatures.
use super::{
    Diagnostic, Error, Union,
    infer::{Function, System},
    shape::Place,
};
use crate::method::demand::{Demand, Requirements};
use std::collections::HashMap;

/// Locations are relative to the function owning the occurrence. A
/// variable shared by name has a fresh meaning after generalization.
#[derive(Clone, Copy, Debug)]
pub enum Slot {
    /// Local zero is the parameter. Column zero is the scalar value
    /// or private bit of an enum. Named type parameters start at one.
    Local(usize, usize),
    Result(usize),
    /// Auxiliary interval center, scoped to a single component.
    Variable(u64),
}

/// Index by function number, leaving missing trailing rows empty.
/// All slot numbers are symbolic, independent of VM layout and folding.
#[derive(Default)]
pub struct Scope {
    pub needs: Requirements,
    pub sites: Vec<Vec<Demand<Slot>>>,
}

pub(super) struct Plan {
    needs: Requirements,
    sites: Vec<Uses>,
}

struct Uses {
    items: Vec<Demand<Slot>>,
    locals: Vec<Place>,
}

impl Plan {
    pub(super) fn prepare(count: usize, scope: Scope) -> Result<Option<Self>, Diagnostic> {
        if scope.sites.len() > count {
            return Err(Diagnostic {
                function: count,
                error: Error::MissingTarget(count),
            });
        }
        if scope.sites.iter().all(Vec::is_empty) {
            return Ok(None);
        }
        Ok(Some(Self {
            needs: scope.needs,
            sites: scope
                .sites
                .into_iter()
                .map(|items| Uses {
                    items,
                    locals: Vec::new(),
                })
                .collect(),
        }))
    }

    pub(super) fn record(&mut self, owner: usize, locals: &mut Vec<Place>) {
        if let Some(uses) = self.sites.get_mut(owner)
            && !uses.items.is_empty()
        {
            uses.locals = std::mem::take(locals);
        }
    }

    /// Called once after the component's calls have been linked. Consume
    /// its rows, so no constraint can capture a previous component's slots.
    pub(super) fn attach(
        &mut self,
        members: &[usize],
        functions: &[Function],
        graph: &mut System,
    ) -> Result<(), Diagnostic> {
        let mut vars = HashMap::new();
        let mut items = Vec::new();
        for &i in members {
            let Some(uses) = self.sites.get_mut(i) else {
                continue;
            };
            let locals = std::mem::take(&mut uses.locals);
            let mut resolve = |slot| match slot {
                Slot::Local(pos, col) => column(*locals.get(pos).ok_or(Error::Unbound(pos))?, col),
                Slot::Result(col) => column(functions[i].result, col),
                Slot::Variable(key) => Ok(*vars
                    .entry(key)
                    .or_insert_with(|| graph.fresh(Union::NEVER) as u64)),
            };
            for item in std::mem::take(&mut uses.items) {
                items.push(
                    item.try_map(&mut resolve)
                        .map_err(|error| Diagnostic { function: i, error })?,
                );
            }
        }
        if !items.is_empty() {
            for group in self.needs.group(&items) {
                for (i, j) in group.constraints {
                    if i != j {
                        graph.edge(i as usize, j as usize);
                    }
                }
            }
        }
        Ok(())
    }
}

fn column(p: Place, col: usize) -> Result<u64, Error> {
    if col >= p.shape.width() {
        return Err(Error::Inconsistent);
    }
    Ok((p.first + col) as u64)
}
