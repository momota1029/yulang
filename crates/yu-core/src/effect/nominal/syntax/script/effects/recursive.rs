//! Close the return shapes of a recursive handler. Each recursive case
//! was emitted against the seed sites. A later site may share its arm
//! only with the same symbol, payload tree and register layout.
use super::*;
use crate::recursive::branch::handlers::{Closing, Source};
use std::collections::{BTreeMap, HashSet};

impl Effects {
    pub(super) fn origin(&self, i: usize) -> usize {
        self.origins.get(&i).copied().unwrap_or(i)
    }
}

impl Driver<'_> {
    pub(super) fn recursive_cases(
        &mut self,
        owner: usize,
        seed: usize,
        result: usize,
        site: &Node,
    ) -> Check<Vec<usize>> {
        let variants = self.effects.closures[&seed].clone();
        let mut groups = HashMap::<usize, Vec<usize>>::new();
        let mut fields = HashMap::<usize, HashSet<usize>>::new();
        let mut pending = Vec::new();
        for v in self.effects.closures[&result].iter() {
            if variants.iter().any(|p| p.tag == v.tag) {
                if !v.other.is_empty() {
                    groups.entry(v.tag).or_default().extend_from_slice(&v.other);
                }
                continue;
            }
            let Some(p) = variants.iter().find(|p| compatible(&p.body, &v.body)) else {
                return Err(unsupported(site));
            };
            let tags = groups.entry(p.tag).or_default();
            tags.push(v.tag);
            tags.extend_from_slice(&v.other);
            let left = layout(&self.steps, p.tag).ok_or_else(|| unsupported(site))?;
            let right = layout(&self.steps, v.tag).ok_or_else(|| unsupported(site))?;
            if left.len() != right.len() {
                return Err(unsupported(site));
            }
            for (a, b) in left.iter().zip(right) {
                let (Source::Cell(a), Source::Cell(b)) = (*a, *b) else {
                    return Err(unsupported(site));
                };
                if matches!(self.publish[a], Event::Pending(_))
                    || matches!(self.publish[b], Event::Pending(_))
                {
                    pending.push((a, b));
                    continue;
                }
                if Event::kind(&self.publish, a) != Event::kind(&self.publish, b) {
                    return Err(mismatch(site));
                }
                match Event::kind(&self.publish, a) {
                    Kind::Closure => {
                        let a = self.effects.origin(a);
                        let b = self.effects.origin(b);
                        if a != b {
                            fields.entry(a).or_default().insert(b);
                        }
                    }
                    Kind::List | Kind::Scalar => self.weak.ties.push((a, b)),
                    _ => return Err(unsupported(site)),
                }
            }
        }
        for (a, b) in pending {
            self.same_layout(a, b, site)?;
            self.weak.ties.push((a, b));
        }
        // The recursive result can carry a thunk to be invoked by the
        // caller after the table is complete. An already emitted call
        // cannot use a partial set of targets.
        for step in &mut self.steps[owner + 1..] {
            if let Step::Handler(op) = step
                && let Control::Closing(Closing::Open {
                    from, tag, other, ..
                }) = op.as_mut()
            {
                let i = self.effects.origin(*from);
                if fields.contains_key(&i) {
                    return Err(unsupported(site));
                }
                if i == seed
                    && let Some(extra) = groups.get(tag)
                {
                    other.extend_from_slice(extra);
                    other.sort_unstable();
                    other.dedup();
                }
            }
        }
        // Share the same representatives with consumers outside the
        // handler. Otherwise every subsequent case duplicates its body
        // for every path by which a thunk may have been returned.
        let mut table = variants.to_vec();
        for v in &mut table {
            if let Some(extra) = groups.remove(&v.tag) {
                v.other.extend(extra);
                v.other.sort_unstable();
                v.other.dedup();
            }
        }
        self.effects.closures.insert(result, table.into());
        let mut updates = Vec::new();
        for &root in fields.keys() {
            let mut work = vec![root];
            let mut seen = HashSet::new();
            let mut choices = BTreeMap::new();
            while let Some(i) = work.pop() {
                if seen.insert(i) {
                    let possible = self
                        .effects
                        .closures
                        .get(&i)
                        .ok_or_else(|| unsupported(site))?;
                    for v in possible.iter() {
                        choices.entry(v.tag).or_insert_with(|| v.clone());
                    }
                    if let Some(more) = fields.get(&i) {
                        work.extend(more);
                    }
                }
            }
            self.effects.families.insert(root);
            updates.push((root, choices.into_values().collect()));
        }
        let mut families: Vec<_> = fields.into_keys().collect();
        families.sort_unstable();
        self.effects.closures.extend(updates);
        Ok(families)
    }
}

fn layout(steps: &[Step], tag: usize) -> Option<&[Source]> {
    let Step::Handler(op) = steps.get(tag)? else {
        return None;
    };
    let Control::Closing(Closing::Pack { layout, .. }) = op.as_ref() else {
        return None;
    };
    Some(layout)
}

// An Open emitted against the seed must reconstruct exactly the same
// data from the same offsets for a later recursive return. Compare the
// typed recipes, including embedded constants, independently of the
// absolute positions of the fields in each activation.
fn compatible(a: &Data, b: &Data) -> bool {
    let mut work = vec![(a, b)];
    let mut seen = HashSet::new();
    while let Some((a, b)) = work.pop() {
        match (a, b) {
            (Data::Symbol(x, None), Data::Symbol(y, None)) if x == y => (),
            (Data::Symbol(x, Some(l)), Data::Symbol(y, Some(r))) if x == y => work.push((l, r)),
            (Data::Columns(x), Data::Columns(y)) if x == y => (),
            (Data::Tuple(x), Data::Tuple(y)) if x.len() == y.len() => {
                work.extend(x.iter().zip(y.iter()));
            }
            (Data::Record(x, l), Data::Record(y, r)) if x == y && l.len() == r.len() => {
                if !Rc::ptr_eq(l, r) && seen.insert((Rc::as_ptr(l), Rc::as_ptr(r))) {
                    for (name, field) in l.iter() {
                        let Some(other) = r.get(name) else {
                            return false;
                        };
                        work.push((field, other));
                    }
                }
            }
            (Data::Closure(x), Data::Closure(y))
            | (Data::Sequence(x), Data::Sequence(y))
            | (Data::Pending(x), Data::Pending(y))
                if x == y => {}
            (Data::Inferred(x, t), Data::Inferred(y, u)) if t == u && same_leaf(x, y) => (),
            (Data::Scalar(t, x), Data::Scalar(u, y)) if t == u && same_leaf(x, y) => (),
            (Data::Never(_), Data::Never(_)) => (),
            _ => return false,
        }
    }
    true
}

fn same_leaf(mut a: &Expr, mut b: &Expr) -> bool {
    loop {
        match (a, b) {
            (Expr::Read(x), Expr::Read(y)) => return x == y,
            (Expr::Literal(x), Expr::Literal(y)) => return x == y,
            (Expr::Ascribe(x, l), Expr::Ascribe(y, r)) if x == y => (a, b) = (l, r),
            _ => return false,
        }
    }
}
