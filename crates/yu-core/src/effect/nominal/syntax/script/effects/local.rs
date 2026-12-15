//! §5.1. An operation-local variable is fresh in each arm and cannot
//! occur in a type shared with the surrounding context.
use super::*;

impl Effects {
    // At most two direct type variables occur in a unary signature.
    // Instantiate them afresh per arm, even at the same operation.
    pub(super) fn open_signature(&mut self, id: usize) -> (Ty, Ty) {
        let sig = &self.catalog.ops[id];
        let mut fresh = [None, None];
        let mut open = |ty| match ty {
            Ty::Local(i) => Ty::Local(*fresh[i].get_or_insert_with(|| {
                let id = self.next_local;
                self.next_local += 1;
                id
            })),
            ty => ty,
        };
        (open(sig.input), open(sig.output))
    }
}

// ArmScope.closed_exact. A weak binding may only mention abstract
// types that were already in scope when the binding was created.
// Its projections inherit that limit even if first used inside an arm.
impl Data {
    pub(in super::super) fn within_scope(&self, limit: usize) -> bool {
        let mut todo = Vec::new();
        let mut seen = std::collections::HashSet::new();
        let mut first = Some(self);
        while let Some(v) = first.take().or_else(|| todo.pop()) {
            let env = match v {
                Self::Abstract(i) if *i >= limit => return false,
                Self::Resume(k) if matches!(k.reply, Ty::Local(i) if i >= limit) => return false,
                Self::Lambda(e, ..) | Self::Thunk(e, ..) | Self::Continuation(e, _, _) => {
                    Some(e.as_ref())
                }
                Self::Fold(f) => {
                    todo.push(&f.source);
                    todo.extend(f.seed.iter());
                    None
                }
                Self::Partial(p) => Some(&p.local),
                Self::Handler(_, Some(bound)) => {
                    if let Some((_, env)) = &bound.delayed {
                        todo.extend(env.names.values());
                    }
                    Some(&bound.local)
                }
                Self::Callback(f) => {
                    todo.push(&f.callee);
                    None
                }
                Self::Keyed(v, _) | Self::Restricted(_, v) | Self::Symbol(_, Some(v)) => {
                    todo.push(v);
                    None
                }
                Self::Tuple(_) | Self::List(_) => {
                    todo.extend(v.elements());
                    None
                }
                Self::Record(_, fields) => {
                    todo.extend(fields.values());
                    None
                }
                _ => None,
            };
            if let Some(env) = env {
                if !seen.insert(std::ptr::from_ref(env)) {
                    continue;
                }
                todo.extend(env.names.values());
                if let Some((_, marker)) = &env.marker {
                    todo.push(marker);
                }
            }
        }
        true
    }
}
