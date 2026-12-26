//! Extend a closed library by one fresh unary binding. No old body can
//! mention the added name, so only the new vertex can introduce a cycle.
use super::super::{Library, Prelude, Symbols, function_scope, methods};
use super::{Edits, K, Node, Object, Objects, Rc, same_tree};
use crate::effect::nominal::syntax::{declarations, modules::binding_header};

impl Objects {
    // The local parser verified the old file and the splice. Check each
    // retained object in binding order, ignoring intervening expressions.
    // Keep the new table private until the complete extension succeeds.
    pub(in super::super) fn extend(
        &self,
        lib: &Prelude,
        types: &declarations::Scope,
        items: impl Iterator<Item = Node>,
        statement: usize,
    ) -> Option<(Library, Self)> {
        let old = self.closed.len();
        if old == 0 {
            return None;
        }
        let size = old + 1;
        let mut symbols = Symbols::with_capacity(size);
        let mut names = Vec::with_capacity(size);
        let mut objects = Vec::with_capacity(size);
        let mut slots = Vec::with_capacity(size);
        let mut gap = None;
        for (position, item) in items.enumerate() {
            let i = names.len();
            let (name, rhs, saved) = if position == statement {
                let (name, param, rhs) = lib.recursive_binding(&item, types).ok()?;
                gap = Some((i, param.filter(|p| !p.annotated())?, rhs.clone()));
                (Rc::<str>::from(name), rhs, None)
            } else if item.kind() == K::BindingStatement {
                let prev = i - usize::from(gap.is_some());
                let entry = self.slots.get(prev)?.as_ref()?;
                let rhs = item.last_child()?.first_child()?;
                if entry.body.param.annotated()
                    || !same_tree(&entry.body.header, binding_header(&item.green())?)
                    || !same_tree(&entry.body.rhs, &rhs.green())
                {
                    return None;
                }
                (self.names[prev].clone(), rhs, Some(entry))
            } else if item.kind() == K::OperatorChain {
                continue;
            } else {
                return None;
            };
            if symbols.insert(name.clone(), (rhs.clone(), i)).is_some() {
                return None;
            }
            names.push(name);
            slots.push(saved);
            objects.push(rhs);
        }
        let (at, param, rhs) = gap?;
        if names.len() != size {
            return None;
        }
        let methods = methods::Methods::default();
        let mut scope = function_scope(lib, types, &symbols, &methods);
        let code = scope.function(param.name.clone(), &rhs).ok()?;
        if !scope.lifted.is_empty() {
            return None;
        }
        let mut next = Self {
            names: Rc::new(names),
            slots: slots
                .into_iter()
                .map(|s| s.map(|entry| entry.shifted(at)))
                .collect(),
            reindexed: old,
            ..Self::default()
        };
        let mut edit = Edits {
            old: &self.slots,
            next: &mut next,
            gap: Some(at),
        };
        if !matches!(edit.save(at, param, &rhs, code), Object::Shared(_)) {
            return None;
        }
        let mut compiled = self.closed.clone();
        compiled.insert(at, false);
        // A call into an old cycle does not make the caller recursive.
        // Only a self edge starts a new closure. Previously marked vertices
        // already have all their callees marked, even after relocation.
        if next.slots[at].as_ref()?.targets.contains(&at) {
            let mut pending = vec![at];
            while let Some(i) = pending.pop() {
                if !std::mem::replace(&mut compiled[i], true) {
                    pending.extend_from_slice(&next.slots[i].as_ref()?.targets);
                }
            }
        }
        next.closed = compiled.clone();
        next.extended = true;
        let objects = next
            .slots
            .iter()
            .zip(objects)
            .map(|(slot, site)| slot.clone().map(|f| (Object::Shared(f), site)))
            .collect();
        let library = Library {
            symbols,
            objects,
            compiled,
            addresses: vec![0; size],
            declarations: size,
            ..Library::default()
        };
        Some((library, next))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::effect::nominal::syntax::branch::recursion::ObjectCache;

    fn check(
        old: Objects,
        text: &str,
        fresh: Option<usize>,
        extended: bool,
        active: &[bool],
    ) -> Objects {
        let lib = Prelude::standard().unwrap();
        let root = lib.parse(text.into()).unwrap();
        let mut next = Objects::default();
        let mut library = lib
            .recursive_library(
                || root.children(),
                &lib.exports,
                Some(ObjectCache {
                    old: &old,
                    next: &mut next,
                    fresh,
                }),
            )
            .unwrap();
        let mut full = lib
            .recursive_library(|| root.children(), &lib.exports, None)
            .unwrap();
        assert_eq!(next.extended, extended, "{text}");
        assert_eq!(library.compiled, active, "{text}");
        assert_eq!(library.compiled, full.compiled);
        assert_eq!(library.symbols, full.symbols);
        library.complete(std::iter::empty()).unwrap();
        full.complete(std::iter::empty()).unwrap();
        assert_eq!(library.addresses, full.addresses);
        assert_eq!(library.sites, full.sites);
        next
    }

    #[test]
    fn complete_only_the_inserted_symbol_even_after_an_expression() {
        let lib = Prelude::standard().unwrap();
        let old = check(
            Objects::default(),
            "our a x = 1\nsay (a 0)\nour b x = x",
            None,
            false,
            &[false; 2],
        );
        let text = "our a x = 1\nsay (a 0)\nour gap x = 1\nour b x = x";
        let root = lib.parse(text.into()).unwrap();
        for (inferred, active) in [(true, false), (false, false), (false, true)] {
            let mut next = Objects::default();
            let mut added = lib
                .recursive_library(
                    || root.children(),
                    &lib.exports,
                    Some(ObjectCache {
                        old: &old,
                        next: &mut next,
                        fresh: Some(2),
                    }),
                )
                .unwrap();
            assert!(next.acyclic_extension());
            let mut full = lib
                .recursive_library(|| root.children(), &lib.exports, None)
                .unwrap();
            let (site, symbol) = added.symbols["gap"].clone();
            assert_eq!(symbol, 1);
            if active {
                added.activate(symbol).unwrap();
                full.activate(symbol).unwrap();
            }
            let checked = inferred.then_some(&site);
            added.complete_added(symbol, checked.into_iter()).unwrap();
            full.complete(
                [&added.symbols["a"].0, &added.symbols["b"].0]
                    .into_iter()
                    .chain(checked),
            )
            .unwrap();
            assert_eq!(added.addresses, full.addresses);
            assert_eq!(added.sites, full.sites);
            assert_eq!(added.functions.len(), usize::from(!inferred));
        }
    }

    #[test]
    fn only_a_new_cycle_extends_reachability_and_a_replacement_can_shrink_it() {
        let base = "our a x = b x\nour b x = a x\nour leaf x = 4\nour relay x = leaf x";
        let old = check(
            Objects::default(),
            base,
            None,
            false,
            &[true, true, false, false],
        );
        let caller = format!("our caller x = a x\n{base}");
        let old = check(
            old,
            &caller,
            Some(0),
            true,
            &[false, true, true, false, false],
        );
        let cycle = format!("{caller}\nour looped x = looped (relay x)");
        let old = check(
            old,
            &cycle,
            Some(5),
            true,
            &[false, true, true, true, true, true],
        );
        let changed = format!("{caller}\nour looped x = x");
        let old = check(
            old,
            &changed,
            None,
            false,
            &[false, true, true, false, false, false],
        );
        let last = format!("{changed}\nour end x = relay x");
        check(
            old,
            &last,
            Some(6),
            true,
            &[false, true, true, false, false, false, false],
        );
    }

    #[test]
    fn an_unavailable_new_target_keeps_its_next_caller_out_of_the_library() {
        let old = check(Objects::default(), "our id x = x", None, false, &[false]);
        let with_emit = "our id x = x\nour emit x = say x";
        let old = check(old, with_emit, Some(1), false, &[false; 2]);
        assert!(old.closed.is_empty());
        let caller = format!("our caller x = emit x\n{with_emit}");
        let new = check(old, &caller, Some(0), false, &[false; 3]);
        assert!(new.closed.is_empty());
    }
}
