//! Keep only a bounded number of successful translations per Program.
//! Replay the shape of the imports in preorder, binding leaves to the
//! current VM. Each hit checks all callable identities and partitions
//! the current state references by position again.
use super::*;
use std::sync::Mutex;

#[derive(Default)]
pub(in super::super::super) struct WalkCache(Mutex<Vec<Arc<Template>>>);

impl WalkCache {
    #[cfg(all(test, feature = "jit", target_pointer_width = "64"))]
    pub(super) fn warm(&self) {
        for plan in self.0.lock().unwrap().iter() {
            plan.heat.record(1 << 20);
        }
    }

    pub(super) fn remember(&self, plan: &Arc<Template>) {
        if let Ok(mut entries) = self.0.try_lock() {
            entries.truncate(7);
            entries.insert(0, Arc::clone(plan));
        }
    }
}

pub(super) fn resolve<'a, const T: bool>(
    m: &'a Machine<'_, T>,
    id: u32,
    tree: usize,
) -> Option<(Arc<Template>, Inputs<'a>, bool)> {
    if let Ok(mut entries) = m.p.walks.0.try_lock() {
        for i in 0..entries.len() {
            let plan = &entries[i];
            if plan.id == id
                && let Some(inputs) = plan.bind(m)
            {
                let plan = Arc::clone(plan);
                entries[..=i].rotate_right(1);
                return Some((plan, inputs, true));
            }
        }
    }
    let plan = lower::compile(m, id, tree)?;
    let inputs = plan.bind(m)?;
    Some((Arc::new(plan), inputs, false))
}

pub(super) enum Binding {
    Argument(usize),
    Literal(Word),
    Root(Src),
    Data,
    Product(usize),
    Scalar,
    Width,
    Function(u32, usize, usize),
}

pub(super) fn function(v: &V) -> Option<(u32, &[V], &[V])> {
    let (target, prefix) = match v.numeric_view()? {
        V::Partial(part) => (part.callee.numeric_view()?, &part.args[..]),
        f => (f, &[][..]),
    };
    match target {
        V::Function(id) => Some((*id, &[], prefix)),
        V::Closure(id, f) => Some((*id, &f.captures, prefix)),
        _ => None,
    }
}

pub(super) fn root<'a, const T: bool>(m: &'a Machine<'_, T>, src: Src) -> Option<&'a V> {
    match src {
        Src::Local(i) => m.regs.get(m.base + i as usize),
        Src::Global(i) => m.globals.get(i as usize)?.as_ref(),
        Src::Const(i) => m.constants.get(i as usize),
        _ => None,
    }
}

impl Template {
    fn bind<'a, const T: bool>(&self, m: &'a Machine<'_, T>) -> Option<Inputs<'a>> {
        let state = match self.handler {
            None => 0,
            Some(Handler::Resume { key, table }) => m.ssa_seed(key, table)??,
            Some(Handler::Abort { key, table }) => {
                if m.abortive_table(key)? != table {
                    return None;
                }
                0
            }
        };
        let key = self.handler.map(Handler::key);
        // Every virtual parameter owner is younger than the selected
        // handler. A denied guard may cancel only against its own fresh
        // activation, without another restricted crossing in between.
        if let Some(k) = key
            && !m.unrestricted(k)
            && self
                .grants
                .iter()
                .any(|&i| !m.p.permissions[i].allows(m.p.parents[k]))
        {
            return None;
        }
        let mut input = Inputs {
            cells: Cells::new(),
            aliases: SmallVec::new(),
            state,
            fixed: SmallVec::new(),
            initial: [Cell::EMPTY; ARGS],
        };
        let mut pending = SmallVec::<[&V; 8]>::new();
        for action in &self.bindings {
            match *action {
                Binding::Argument(i) => input.initial[i] = Cell::input(&m.regs[m.base + 1 + i])?,
                Binding::Literal(w) => input.fixed.push(Cell::Scalar(w)),
                Binding::Root(src) => pending.push(root(m, src)?),
                Binding::Width => {
                    if !matches!(pending.pop()?, V::Width(..)) {
                        return None;
                    }
                }
                Binding::Product(n) => {
                    let V::Tuple(fields, false) = pending.pop()? else {
                        return None;
                    };
                    if fields.len() != n {
                        return None;
                    }
                    pending.extend(fields.iter().rev());
                }
                Binding::Scalar => {
                    let x = Cell::input(pending.pop()?)?.number()?;
                    input.fixed.push(Cell::Scalar(x));
                }
                Binding::Data => input.fixed.push(Cell::input(pending.pop()?)?),
                Binding::Function(id, n, p) => {
                    let v = pending.pop()?;
                    if let Some(k) = key {
                        // Calling a closure may reinstall previously saved
                        // owners. Do not skip that step if it could change
                        // which restricted crossing is matched.
                        let restricted = !m.unrestricted(k);
                        m.ssa_callable(k, v)?;
                        let target = match v.numeric_view()? {
                            V::Partial(part) => {
                                if restricted && !part.owners.is_empty() {
                                    return None;
                                }
                                m.ssa_callable(k, &part.callee)?;
                                part.callee.numeric_view()?
                            }
                            f => f,
                        };
                        if restricted && matches!(target,V::Closure(_,f) if !f.owners.is_empty()) {
                            return None;
                        }
                    }
                    let (actual, up, prefix) = function(v)?;
                    if (actual, up.len(), prefix.len()) != (id, n, p) {
                        return None;
                    }
                    pending.extend(up.iter().rev());
                    pending.extend(prefix.iter().rev());
                }
            }
        }
        debug_assert!(pending.is_empty());
        // A resumed or stopped handler owns the three slots immediately
        // before the traversal. Only genuinely exterior cells may survive.
        let end = if matches!(self.handler, Some(Handler::Resume { .. })) {
            m.base.checked_sub(3)?
        } else {
            m.base
        };
        for &name in &self.references {
            let Cell::Data(V::Reference(r)) = input.fixed[name as usize] else {
                return None;
            };
            let pos = m.state_position(*r).ok()?;
            let slot = if let Some(i) = input.cells.iter().position(|&(at, _)| at == pos) {
                i
            } else {
                let value = Word::number(m.regs[..end].get(pos)?)?;
                input.cells.push((pos, value));
                input.cells.len() - 1
            };
            input.aliases.push(slot);
        }
        Some(input)
    }
}
