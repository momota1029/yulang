//! Extend a closed library by one fresh unary binding. No old body can
//! mention the added name, so only the new vertex can introduce a cycle.
use super::super::{Flat, Library, Prelude, Site, function_scope, methods};
use super::{Edits, K, Node, Object, Objects, Prefix, Rc};
use crate::effect::nominal::syntax::declarations;

impl Objects {
    // The local parser verified the old file and the splice. Check each
    // retained object in binding order, ignoring intervening expressions.
    // Keep the new table private until the complete extension succeeds.
    pub(in super::super) fn extend(
        &self,
        lib: &Prelude,
        types: &declarations::Scope,
        root: &Node,
        statement: usize,
    ) -> Option<(Library, Self, Rc<Flat>)> {
        let old = self.closed.len();
        if old == 0 {
            return None;
        }
        let size = old + 1;
        let mut names = Vec::with_capacity(size);
        let mut sites = Vec::with_capacity(size);
        let mut gap = None;
        let items = Flat::new(root);
        for (position, item) in items.nodes().enumerate() {
            let i = names.len();
            let (name, site) = if position == statement {
                let (name, param, rhs) = lib.recursive_binding(items.item(position), types).ok()?;
                gap = Some((i, param.filter(|p| !p.annotated())?, rhs.clone()));
                (Rc::<str>::from(name), Site::Body(rhs))
            } else if item.kind() == K::BindingStatement.into() {
                let prev = i - usize::from(gap.is_some());
                let entry = self.slots.get(prev)?.as_ref()?;
                if entry.body.param.annotated() {
                    return None;
                }
                let site =
                    Site::retained(&items, position, item, &entry.body.header, &entry.body.rhs)?;
                (self.names[prev].clone(), site)
            } else if item.kind() == K::OperatorChain.into() {
                continue;
            } else {
                return None;
            };
            names.push(name);
            sites.push(site);
        }
        let (at, param, rhs) = gap?;
        if names.len() != size {
            return None;
        }
        // A closed snapshot already checked every old spelling for
        // uniqueness. Copy the buckets and shift their logical indices
        // without hashing the whole file. Never mutate the rollback base.
        let mut symbols = self.symbols.as_deref()?.clone();
        if at < old {
            for id in symbols.values_mut() {
                *id += usize::from(*id >= at);
            }
        }
        if symbols.insert(names[at].clone(), at).is_some() {
            return None;
        }
        let symbols = Rc::new(symbols);
        let methods = methods::Methods::default();
        let mut scope = function_scope(lib, types, &symbols, &methods);
        let code = scope.function(param.name.clone(), &rhs).ok()?;
        if !scope.lifted.is_empty() {
            return None;
        }
        let mut next = Self {
            names: Rc::new(names),
            symbols: Some(symbols.clone()),
            slots: Rc::new(
                self.slots[..at]
                    .iter()
                    .chain([&None])
                    .chain(&self.slots[at..])
                    .map(|s| s.as_ref().map(|entry| entry.shifted(at)))
                    .collect(),
            ),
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
        let library = Library {
            symbols,
            prefix: Some(Prefix {
                slots: next.slots.clone(),
                sites,
            }),
            compiled,
            addresses: vec![0; size],
            declarations: size,
            ..Library::default()
        };
        Some((library, next, items))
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
        let (mut library, _) = lib
            .flat_library(
                &root,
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
        for (name, &id) in full.symbols.iter() {
            let expected = full.site(id).unwrap().body();
            assert_eq!(library.symbol(name, expected), Some(id));
        }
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
            let (mut added, _) = lib
                .flat_library(
                    &root,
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
            let symbol = added.symbols["gap"];
            let [a, site, b] = [0, 2, 3].map(|i| {
                root.children()
                    .nth(i)
                    .unwrap()
                    .last_child()
                    .unwrap()
                    .first_child()
                    .unwrap()
            });
            Library::take_opened_bodies();
            assert_eq!(symbol, 1);
            if active {
                added.activate(symbol).unwrap();
                full.activate(symbol).unwrap();
            }
            let checked = inferred.then_some(&site);
            added.complete_added(symbol, checked.into_iter()).unwrap();
            assert_eq!(Library::take_opened_bodies(), 0);
            full.complete([&a, &b].into_iter().chain(checked)).unwrap();
            assert_eq!(added.addresses, full.addresses);
            assert_eq!(added.sites, full.sites);
            assert_eq!(added.functions.len(), usize::from(!inferred));
        }
    }

    #[test]
    fn a_case_after_shared_declarations_can_call_a_shifted_function() {
        use crate::recursive::branch::{Expr, Function};
        let lib = Prelude::standard().unwrap();
        let old = check(
            Objects::default(),
            "our a x = b x\nour b x = x",
            None,
            false,
            &[false; 2],
        );
        let root = lib
            .parse("our a x = b x\nour new_fn x = 1\nour b x = x".into())
            .unwrap();
        let (mut library, next, _) = old.extend(lib, &lib.exports, &root, 1).unwrap();
        assert!(Rc::ptr_eq(
            &library.prefix.as_ref().unwrap().slots,
            &next.slots
        ));
        assert!(Rc::ptr_eq(&library.symbols, next.symbols.as_ref().unwrap()));
        assert_eq!(old.symbols.as_ref().unwrap()["b"], 1);
        assert_eq!(library.symbols["b"], 2);
        let first = library.next_symbol();
        assert_eq!(first, 3);
        let call = |id| Function {
            bindings: Vec::new(),
            body: Expr::Call(id, Box::new(Expr::Read(0))),
        };
        let site = root.first_child().unwrap();
        let group = vec![(call(first + 1), site.clone()), (call(0), site.clone())];
        assert_eq!(library.add_case(group).unwrap(), 1);
        assert_eq!(library.next_symbol(), 5);
        assert_eq!(library.activate(2).unwrap(), 4);
        assert_eq!(library.activate(first).unwrap(), 1);
        assert_eq!(library.sites[..2], [site.clone(), site]);
        assert_eq!(library.addresses, [3, 0, 4, 1, 2]);
        assert_eq!(next.slots[0].as_ref().unwrap().targets.as_slice(), [2]);
        assert_eq!(old.slots[0].as_ref().unwrap().targets.as_slice(), [1]);
    }

    #[test]
    fn a_shifted_site_keeps_its_occurrence_even_after_linking() {
        let lib = Prelude::standard().unwrap();
        let old = check(
            Objects::default(),
            "our a x = 7\nsay (a 0)\nour b x = 7",
            None,
            false,
            &[false; 2],
        );
        let text = "our a x = 7\nsay (a 0)\nour café z = 9\nour b x = 7";
        let root = lib.parse(text.into()).unwrap();
        Library::take_opened_bodies();
        let (mut library, next, _) = old.extend(lib, &lib.exports, &root, 2).unwrap();
        assert!(next.acyclic_extension());
        assert_eq!(Library::take_opened_bodies(), 0);
        let [a, gap, b] = [0, 2, 3].map(|i| root.children().nth(i).unwrap());
        let rhs = |item: &Node| item.last_child().unwrap().first_child().unwrap();
        let first = library.declaration_body("a", &a).unwrap().0;
        assert_eq!(first.ancestors().last().unwrap(), root);
        assert_eq!(first, rhs(&a));
        assert_eq!(Library::take_opened_bodies(), 1);
        library.complete([&first, &rhs(&gap)].into_iter()).unwrap();
        assert_eq!(library.sites, [rhs(&b)]);
        assert_eq!(library.sites[0].ancestors().last().unwrap(), root);
        assert_eq!(library.sites[0].text_range(), rhs(&b).text_range());
        assert_eq!(library.activate(2).unwrap(), 1);
        assert_eq!(library.symbol("b", &first), None);
        assert_eq!(library.symbol("b", &rhs(&b)), Some(2));
        assert_eq!(library.declaration_body("b", &b).unwrap().0, rhs(&b));
        assert_eq!(Library::take_opened_bodies(), 1);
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
