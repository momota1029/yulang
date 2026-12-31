//! Keep a private root until the entire reduction succeeds. Nodes on
//! paths shared with older maps become private on their first write.
use super::lower::{Action, Bank, Plan, evaluate};
use super::*;

mod builder;
mod memo;

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(in super::super) fn tree_fold(&self, callee: &V, seq: Src, seed: &V) -> Option<V> {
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
        let reading = matches!(seed, V::Small(_) | V::Tuple(_, false));
        if reading && f.numeric {
            return None;
        }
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
        let mut items = (0..len).map(|i| match range {
            Some((first, _)) => first.checked_add(i as i64).map(V::Small),
            None => source.at(i).ok(),
        });
        // Reserve the callback and the same depth as an individual
        // checked map operation. The two walks are sequential.
        let budget = || {
            let (cost, _) = f.enter(
                p,
                id,
                self.calls.last().map(|r| r.root),
                CallMode::default(),
            );
            walk_budget(self.depth, self.used.checked_add(cost)?)
        };
        if reading {
            let plan = lower::Lookup::lower(p, f.pc, up, seed)?;
            let V::Struct(m, true) = (match plan.receiver {
                Src::Global(i) => self.globals.get(i as usize)?.as_ref()?,
                Src::Up(i) => up.get(i as usize)?,
                _ => return None,
            }) else {
                return None;
            };
            let (less, root) = parts(m)?;
            if root.mobile() {
                return None;
            }
            let order = self.scalar_order(less)?;
            let layout = Layout::new(p, plan.map)?;
            let budget = budget()?;
            // The reported size is only a hint. Every saved answer comes
            // from a checked walk of this root, even with bad metadata.
            let mut memo = memo::Memo::new(len, layout.node(root).map_or(0, |n| n.size));
            return plan.run(items, |key| {
                memo.get(key, |query| {
                    let mut remaining = budget;
                    match layout.seek(root, query, order, &mut remaining, |_, _| {})? {
                        Target::Hit(branch) => Some(Some(branch.item.1)),
                        Target::Empty(_) => Some(None),
                    }
                })
            });
        }
        let Some(plan) = Plan::lower(p, f.pc, up) else {
            if matches!(seed, V::Variant(_, false) | V::Node(_) | V::WideNode(_)) {
                return self.rebuild_fold(id, up, seed, items);
            }
            return None;
        };
        let (map, less, root) = match (plan.map.op, seed) {
            (MapOp::Put, V::Variant(_, false) | V::Node(_) | V::WideNode(_)) => {
                (None, up.first()?, seed)
            }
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
        let budget = budget()?;
        let mut result = root.clone();
        // A direct pair insertion needs neither a tuple object nor a
        // callback at each step. Do not skip a discarded prefix operation.
        if plan.pair
            && plan.prefix.is_empty()
            && let (lower::Input::Field(k), Action::Insert(lower::Input::Field(v))) =
                (plan.key, &plan.action)
            && let Some((owner, _)) = source.pair_owner()
            && let Some(rows) = owner.integer_pairs()
        {
            let mut rest = rows;
            if layout.empty(&result) {
                let n = rows.len().min(builder::CAPACITY);
                result =
                    builder::Builder::fresh(&layout, &result, &rows[..n], k, *v, order, budget)?;
                rest = &rows[n..];
            }
            while !rest.is_empty() {
                let mut tree = builder::Builder::new(&layout, &result);
                rest = tree.insert_pairs(rest, k, *v, order, budget)?;
                result = tree.finish();
            }
        } else {
            let mut slots = Bank::default();
            while items.len() != 0 {
                let mut tree = builder::Builder::new(&layout, &result);
                for item in items.by_ref() {
                    let item = item?;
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
