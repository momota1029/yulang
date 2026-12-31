//! PrivateTree.descend. The slot under the cursor stands for the hole
//! in the composed parent constructors. Failure discards the entire root.
use super::*;
use ordered::Key;

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(in super::super) fn rebuild_fold(
        &self,
        callback: u32,
        up: &[V],
        seed: &V,
        items: impl Iterator<Item = Option<V>>,
    ) -> Option<V> {
        let p = self.p;
        let wrapper = &p.functions[callback as usize];
        let mut caller = self.calls.last().map(|r| r.root);
        let mut budget = self.depth.checked_sub(self.used)?;
        let (key, id, tree, mode) = if matches!(p.code[wrapper.pc], Instr::Case(..)) {
            (Key::item(), callback, 1, CallMode::default())
        } else {
            let (cost, root) = wrapper.enter(p, callback, caller, CallMode::default());
            budget = budget.checked_sub(cost)?;
            caller = Some(root);
            Key::lower(p, wrapper.pc, up)?
        };
        let f = p.functions.get(id as usize)?;
        if f.arity != 2 || !matches!(f.entry, Entry::Code) {
            return None;
        }
        let plan = f.rebuild.get_or_init(|| Plan::read(p, id)).as_deref()?;
        if plan.tree != tree {
            return None;
        }
        let (cost, root) = f.enter(p, id, caller, mode);
        let remaining = budget.checked_sub(cost)?;
        let mut result = seed.clone();
        // Keep one positive dispatch hint for the repeated interior case.
        // An unrelated tag, including a loaded copy, uses source order.
        let mut hint: Option<(Arc<Tag>, &Arm)> = None;
        let mut leaves = SmallVec::new();
        let mut transition = None;
        for item in items {
            let key = key.run(&item?)?;
            let mut place = &mut result;
            let (mut root, mut left) = (root, remaining);
            for level in 0..=256 {
                let V::Variant(label, false) = &*place else {
                    return None;
                };
                let arm = match &hint {
                    Some((tag, arm)) if Arc::ptr_eq(tag, &label.0) => *arm,
                    _ => {
                        let (_, arm) = plan
                            .arms
                            .iter()
                            .find(|(i, _)| p.cases[*i as usize].name == label.0.name)?;
                        if matches!(arm, Arm::Node { .. }) {
                            hint = Some((label.0.clone(), arm));
                        }
                        arm
                    }
                };
                let (width, choices) = match arm {
                    Arm::Base(pc) => {
                        let params = if tree == 1 {
                            [&*place, &key]
                        } else {
                            [&key, &*place]
                        };
                        *place = base(p, *pc, root, params, &mut leaves)?;
                        break;
                    }
                    Arm::Node { width, choices } => (*width as usize, choices),
                    Arm::Miss => return None,
                };
                let V::Variant(label, false) = place else {
                    unreachable!()
                };
                let (tag, payload) = Rc::make_mut(label);
                let V::Tuple(fields, false) = payload.as_mut()? else {
                    return None;
                };
                if fields.len() != width {
                    return None;
                }
                let Step::Child { ctor, index, edge } = choose(choices, fields, &key)? else {
                    break;
                };
                if level == 256 {
                    return None;
                }
                // The root can change on a recursive edge. Only identical
                // constructor and call contexts have the same depth charge.
                let context = (root, ctor, edge);
                let (new, cost, next) = match transition {
                    Some((previous, result)) if previous == context => result,
                    _ => {
                        let new = &p.tags[free_tag(p, ctor, root)? as usize];
                        let (cost, next) =
                            f.enter(p, id, Some(root), CallMode { tail: false, edge });
                        transition = Some((context, (new, cost, next)));
                        (new, cost, next)
                    }
                };
                if !Arc::ptr_eq(new, tag) {
                    *tag = new.clone();
                }
                left = left.checked_sub(cost)?;
                root = next;
                place = &mut Rc::make_mut(fields)[index as usize];
            }
        }
        Some(result)
    }
}
