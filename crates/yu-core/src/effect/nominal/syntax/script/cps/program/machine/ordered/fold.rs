//! Keep a private root until the entire reduction succeeds. Nodes on
//! paths shared with older maps become private on their first write.
use super::lower::{Action, Bank, Code, Input, Op, Plan};
use super::*;

mod builder;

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
        let layout = Layout::new(p, plan.map)?;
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
        let mut indices = 0..len;
        while !indices.is_empty() {
            let mut tree = builder::Builder::new(&layout, &result);
            for i in indices.by_ref() {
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
                tree.apply(key, order, budget, |old| plan.value(&mut slots, &item, old))?;
                if tree.full() {
                    break;
                }
            }
            result = tree.finish();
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

impl Plan {
    fn value(&self, slots: &mut Bank, item: &V, old: Option<&V>) -> Option<V> {
        let input = match &self.action {
            Action::Insert(x) => *x,
            Action::Update { hit, miss } => {
                let arm = if old.is_some() { hit } else { miss };
                evaluate(&arm.code, self.prefix.len(), slots, item, old)?;
                arm.value
            }
        };
        input.read(slots, item, old)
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
