//! Keep a private root until the entire reduction succeeds. Nodes on
//! paths shared with older maps become private on their first write.
use super::lower::{Action, Bank, Code, Input, Op, Plan};
use super::*;

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(in super::super) fn ordered_fold(&self, callee: &V, seq: Src, seed: &V) -> Option<V> {
        let p = self.p;
        let (id, up) = match callee {
            V::Function(id) => (*id, &[][..]),
            V::Closure(id, closure) if closure.guard.is_none() => {
                (*id, closure.captures.as_slice())
            }
            _ => return None,
        };
        let f = p.functions.get(id as usize)?;
        if self.crossings != 0
            || !matches!(f.entry, Entry::Code)
            || f.arity != 2
            || f.lexical != up.len()
            || f.erased != 0
            || f.delayed != 0
            || f.records != 0
            || !f.lists.is_empty()
        {
            return None;
        }
        let plan = Plan::lower(p, f.pc, up)?;
        let (map, less, root) = match (plan.map.op, seed) {
            (MapOp::Put, V::Variant(_, false)) => (None, up.first()?, seed),
            (MapOp::Get { .. } | MapOp::Insert, V::Struct(m, true)) => {
                let (lt, root) = parts(m)?;
                (Some(m), lt, root)
            }
            _ => return None,
        };
        if root.mobile() {
            return None;
        }
        let order = self.scalar_order(less)?;
        let tree = Layout::new(p, plan.map)?;
        // Reserve the callback and the same depth as an individual
        // checked map operation. The two walks are sequential.
        let (cost, _) = f.enter(
            p,
            id,
            self.calls.last().map(|r| r.root),
            CallMode::default(),
        );
        let budget = walk_budget(self.depth, self.used.checked_add(cost)?)?;
        let source = self.read(seq).ok()?;
        let range = if matches!(source, V::Range(_)) {
            let (batch::Source::Range(first), len) = batch::Source::from(&source)? else {
                return None;
            };
            Some((first, len))
        } else {
            None
        };
        let len = match range {
            Some((_, n)) => n,
            None if source.is_list() => source.len().ok()?,
            _ => return None,
        };
        if !(4..=lanes::MAX_CELLS).contains(&len) {
            return None;
        }
        let mut result = root.clone();
        let mut slots = Bank::default();
        for i in 0..len {
            let item = match range {
                Some((first, _)) => V::Small(first.checked_add(i as i64)?),
                None => source.at(i).ok()?,
            };
            if item.mobile()
                || plan.pair && !matches!(&item,V::Tuple(fields,false) if fields.len()==2)
            {
                return None;
            }
            evaluate(&plan.prefix, 0, &mut slots, &item, None)?;
            let key = plan.key.read(&slots, &item, None)?;
            let edit = Edit {
                query: Query::new(&key)?,
                key: &key,
                order,
                item: &item,
                plan: &plan,
            };
            edit.apply(&tree, &mut result, &mut slots, budget)?;
        }
        Some(match map {
            None => result,
            Some(m) => V::Struct(
                Rc::new(value::Instance {
                    layout: m.layout.clone(),
                    fields: vec![less.clone(), result],
                }),
                true,
            ),
        })
    }
}

struct Edit<'a> {
    query: Query<'a>,
    key: &'a V,
    order: Ordering,
    item: &'a V,
    plan: &'a Plan,
}

impl Edit<'_> {
    fn value(&self, slots: &mut Bank, old: Option<&V>) -> Option<V> {
        let input = match &self.plan.action {
            Action::Insert(x) => *x,
            Action::Update { hit, miss } => {
                let arm = if old.is_some() { hit } else { miss };
                evaluate(&arm.code, self.plan.prefix.len(), slots, self.item, old)?;
                arm.value
            }
        };
        input.read(slots, self.item, old)
    }

    // OrderedTree.Update.change_exact. A hit preserves both metrics.
    // Only an insertion needs to refresh the ancestors or rotate.
    fn apply(
        &self,
        tree: &Layout<'_>,
        current: &mut V,
        slots: &mut Bank,
        budget: usize,
    ) -> Option<bool> {
        let rest = budget.checked_sub(1)?;
        if tree.empty(current) {
            let v = self.value(slots, None)?;
            *current = tree.make(1, 1, (self.key, &v), current.clone(), current.clone());
            return Some(true);
        }
        let V::Variant(tag, false) = current else {
            return None;
        };
        if !Arc::ptr_eq(&tag.0, tree.node) {
            return None;
        }
        let V::Tuple(items, false) = Rc::make_mut(tag).1.as_mut()? else {
            return None;
        };
        let [V::Small(height), V::Small(size), k, v, l, r] = Rc::make_mut(items).as_mut_slice()
        else {
            return None;
        };
        let direction = self.query.compare(k)?;
        if direction == Equal {
            *v = self.value(slots, Some(v))?;
            *k = self.key.clone();
            return Some(false);
        }
        let child = if direction == self.order {
            &mut *l
        } else {
            &mut *r
        };
        if !self.apply(tree, child, slots, rest)? {
            return Some(false);
        }
        let (a, nl) = tree.metrics(l)?;
        let (b, nr) = tree.metrics(r)?;
        if a.abs_diff(b) <= 1 {
            *height = a.max(b).checked_add(1)?;
            *size = nl.checked_add(nr)?.checked_add(1)?;
        } else {
            *current = tree.balance((k, v), l.clone(), r.clone())?;
        }
        Some(true)
    }
}

impl Input {
    fn read(self, bank: &Bank, item: &V, old: Option<&V>) -> Option<V> {
        match self {
            Self::Item => Some(item.clone()),
            Self::Field(i) => item.at(i).ok(),
            Self::Old => old.cloned(),
            Self::Number(x) => Some(V::Small(x)),
            Self::Result(i) => Some(V::Small(bank[i])),
        }
    }
}

// Evaluate even unused instructions. A non-integer, overflow or zero
// denominator must return to the original program before publication.
fn evaluate(code: &Code, offset: usize, bank: &mut Bank, item: &V, old: Option<&V>) -> Option<()> {
    for (i, &(op, a, b)) in code.iter().enumerate() {
        let (V::Small(x), V::Small(y)) = (a.read(bank, item, old)?, b.read(bank, item, old)?)
        else {
            return None;
        };
        bank[offset + i] = match op {
            Op::Binary(Arithmetic::Add) => x.checked_add(y)?,
            Op::Binary(Arithmetic::Sub) => x.checked_sub(y)?,
            Op::Binary(Arithmetic::Mul) => x.checked_mul(y)?,
            Op::Division(div) => div.checked(x, y)?,
            _ => return None,
        };
    }
    Some(())
}
