//! Definite written kinds of resolved structure parameters.
use super::*;

pub(in super::super) type Facts = rustc_hash::FxHashMap<Slot, u8>;

// Only actually witnessed kinds propagate. A use of a nominal argument
// waits for its resolved formal; a newly witnessed bit wakes its pending
// uses once. Type opens the actual as a value expression, whereas Row
// records only a bare variable under transparent parentheses.
pub(in super::super) fn infer(d: &Driver<'_>, owners: impl Iterator<Item = usize>) -> Facts {
    let mut facts = Facts::default();
    let mut wait = rustc_hash::FxHashMap::<Slot, Vec<(Owner, Node, u8)>>::default();
    let mut todo = Vec::new();
    for id in owners {
        if let Some((name, _)) = d.attached.layout_by_id(id)
            && let Some(shape) = d.shapes.get(name.as_ref())
            && shape.variables().next().is_some()
        {
            let owner = Owner { id, shape };
            todo.extend(
                shape
                    .ordered
                    .iter()
                    .map(|(key, _)| (owner, shape.types[key].clone(), Sort::Value)),
            );
        }
    }
    while let Some((owner, node, sort)) = todo.pop() {
        let mut gained = smallvec::SmallVec::<[(Slot, Sort); 4]>::new();
        walk(
            d,
            &node,
            sort,
            |site, kind| {
                if let Some(t) = variable_token(site)
                    && let Some(slot) = owner.shape.slot(t.text())
                {
                    gained.push(((owner.id, slot), kind));
                }
            },
            |slot, actual, intrinsic| {
                let known = facts.get(&slot).copied().unwrap_or(0) | intrinsic;
                let missing = (Sort::Value.bit() | Sort::Row.bit()) & !known;
                if missing != 0 {
                    wait.entry(slot)
                        .or_default()
                        .push((owner, actual.clone(), missing));
                }
                known
            },
        );
        for (slot, kind) in gained {
            let mask = facts.entry(slot).or_default();
            if *mask & kind.bit() != 0 {
                continue;
            }
            *mask |= kind.bit();
            if let Some(uses) = wait.get(&slot) {
                todo.extend(
                    uses.iter()
                        .filter(|(_, _, missing)| *missing & kind.bit() != 0)
                        .map(|(owner, actual, _)| (*owner, actual.clone(), kind)),
                );
            }
        }
    }
    facts
}

#[derive(Clone, Copy)]
struct Owner<'a> {
    id: usize,
    shape: &'a attached::Shape,
}
