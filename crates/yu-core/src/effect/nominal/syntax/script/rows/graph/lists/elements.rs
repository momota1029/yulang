//! ElementsWave.wave_exact. A scalar pass may update lower bounds in
//! source order, but every update adds the same integer atom.
use super::*;

#[derive(Default, Copy, Clone)]
struct Facts {
    lower: Bound,
    missing: bool,
}

impl Facts {
    fn include(&mut self, other: Self) {
        self.lower = self.lower.join(other.lower);
        self.missing |= other.missing;
    }
}

// Small cones have bounded cost even when requested repeatedly. Use
// the same reduction on completed SCCs when an input is shared deeply.
fn read<T: Copy>(
    g: &Graph,
    table: &mut Cones<T>,
    root: Id,
    local: impl Fn(Id) -> T,
    merge: impl Fn(&mut T, T),
) -> T {
    let row = &g.before[root];
    if row.len() <= 2 && row.iter().all(|&i| g.before[i].is_empty()) {
        let mut value = local(root);
        for &i in row {
            merge(&mut value, local(i));
        }
        value
    } else {
        table.read(root, |i| &g.before[i], local, merge)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Action {
    Keep,
    Reject,
    Range,
    Missing,
}

impl Facts {
    fn decide(self, g: &Graph, key: Option<&Selector>) -> Action {
        if self.missing && key.is_none_or(|k| k.declaration.is_none()) {
            return Action::Missing;
        }
        let lower = self.lower;
        if lower == Bound::NEVER || lower.scalars.contains(Base::Str) {
            return Action::Keep;
        }
        if key.is_some() {
            if g.fixed_receiver(lower, key) {
                Action::Keep
            } else {
                Action::Reject
            }
        } else if lower == Bound::RANGE {
            Action::Range
        } else if lower.range {
            Action::Keep
        } else {
            Action::Reject
        }
    }
}

// Only annotated writes can affect a subsequent closed observation.
// Allocate the transpose on the first such change. Once a bit has
// reached a port it has also reached all of that port's consumers.
struct Written {
    next: representations::Successors,
    marked: Vec<bool>,
    stack: Vec<Id>,
}

impl Written {
    fn new(g: &Graph) -> Self {
        Self {
            next: representations::transpose(g),
            marked: vec![false; g.ports.len()],
            stack: Vec::new(),
        }
    }

    fn add(&mut self, item: Id) {
        if std::mem::replace(&mut self.marked[item], true) {
            return;
        }
        self.stack.push(item);
        while let Some(i) = self.stack.pop() {
            for &j in &self.next[i] {
                if !std::mem::replace(&mut self.marked[j], true) {
                    self.stack.push(j);
                }
            }
        }
    }
}

impl Graph {
    pub(super) fn scalar_wave(&mut self) -> Option<bool> {
        let mut table = Cones::default();
        let mut actions = smallvec::SmallVec::<[(Facts, Action); 8]>::new();
        let mut silent = true;
        let products = !self.product_bounds.is_empty();
        for &(source, ref key, _) in &self.elements {
            let facts = read(
                self,
                &mut table,
                source,
                |i| Facts {
                    lower: Bound::NEVER.join(self.ports[i].lower),
                    missing: products
                        && self.product_bounds.get(&i).is_some_and(|bounds| {
                            bounds.iter().any(|&id| self.missing_element_method(id))
                        }),
                },
                Facts::include,
            );
            let action = facts.decide(self, key.as_ref());
            silent &= action == Action::Keep;
            actions.push((facts, action));
        }
        // Waiting can turn a rejection or range into Keep. It can
        // never enable an action, or hide a missing method.
        if silent {
            return Some(true);
        }
        drop(table);
        let inputs = self.element_inputs();
        let mut waiting = Cones::default();
        let mut written: Option<Written> = None;
        let requests = std::mem::take(&mut self.elements);
        let n = requests.len();
        for (index, ((source, key, item), (mut facts, mut action))) in
            requests.into_iter().zip(actions).enumerate()
        {
            if written.as_ref().is_some_and(|w| w.marked[source]) {
                facts.lower = facts.lower.join(Bound::scalar(Base::Int));
                action = facts.decide(self, key.as_ref());
            }
            if action == Action::Missing {
                return Some(false);
            }
            if action == Action::Keep
                || read(
                    self,
                    &mut waiting,
                    source,
                    |i| self.ports[i].waiting(inputs.contains(&i)),
                    |a, b| *a |= b,
                )
            {
                self.elements.push((source, key, item));
                continue;
            }
            if action == Action::Reject {
                return Some(false);
            }
            if !self.leaf(item) {
                return None;
            }
            let p = &mut self.ports[item];
            let old = p.lower;
            p.lower = old.join(Bound::scalar(Base::Int));
            if p.annotated && old != p.lower && index + 1 < n {
                written.get_or_insert_with(|| Written::new(self)).add(item);
            }
        }
        Some(true)
    }
}

#[cfg(test)]
mod tests;
