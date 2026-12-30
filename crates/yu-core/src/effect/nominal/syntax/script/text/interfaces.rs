//! Demand.exact. Each key is a group of declarations that must be
//! inferred together in its own environment. The inference driver used to
//! prepare a group cannot see any client's interfaces, even on a warm hit.
use super::*;
use std::sync::OnceLock;

type Group = &'static [(&'static str, &'static str)];
const GROUPS: &[Group] = &[
    &[(LIST, "list")],
    &[(RESULT, "result")],
    &[("std::data::opt", "opt")],
    &[("std::int", "int")],
    &[(FLOATS, "float")],
    &[("std::data::range", "range")],
    &[(STRINGS, "str")],
    &[("std::text::regex", "regex")],
    // Path calls bytes directly, so their qualified references share schemes.
    &[("std::text::bytes", BYTES), ("std::text::path", PATH)],
];

// A conservative name index, built from the same standard sources.
// A hit still needs the declaration's actual method table.
fn candidates(name: &str) -> &'static [Module] {
    include!(concat!(env!("OUT_DIR"), "/method_sources.rs"))
}

fn mentions(group: Group, modules: &[Module]) -> bool {
    group
        .iter()
        .any(|&(path, _)| Module::values(path).is_some_and(|(_, m)| modules.contains(&m)))
}

type Exports = HashMap<&'static str, Interface>;

#[derive(Default)]
pub(in super::super::super) struct Interfaces([OnceLock<Exports>; GROUPS.len()]);

// Constraint construction uses Option for an unresolved receiver. Keep
// a standard-library failure distinct and reject the image before emission.
pub(in super::super) struct Lookup<'a> {
    lib: &'a Prelude,
    failure: std::cell::OnceCell<Diagnostic>,
}

impl<'a> Lookup<'a> {
    pub(in super::super) fn new(lib: &'a Prelude) -> Option<Self> {
        lib.standard_entry.then(|| Self {
            lib,
            failure: Default::default(),
        })
    }

    pub(in super::super) fn finish(self) -> Check<()> {
        self.failure.into_inner().map_or(Ok(()), Err)
    }

    pub(in super::super) fn get(&self, key: &str) -> Option<&'a Interface> {
        let path = match key {
            STR_REF | LINES | REF_LINES | CHAR => STRINGS,
            other => other,
        };
        let i = GROUPS
            .iter()
            .position(|group| group.iter().any(|&(p, _)| p == path))?;
        self.group(i)?.get(key)
    }

    pub(in super::super) fn enumeration(&self, id: usize) -> Option<&'a Interface> {
        for (i, group) in GROUPS.iter().enumerate() {
            for &(path, owner) in *group {
                if self.lib.exports.owner(owner) == Some(id) {
                    return self.group(i)?.get(path);
                }
            }
        }
        None
    }

    pub(in super::super) fn has_method(&self, name: &str) -> bool {
        let modules = candidates(name);
        !modules.is_empty()
            && GROUPS.iter().enumerate().any(|(i, &group)| {
                mentions(group, modules)
                    && self.group(i).is_some_and(|exports| {
                        exports.values().any(|ts| ts.methods.contains_key(name))
                    })
            })
    }

    fn group(&self, index: usize) -> Option<&'a Exports> {
        let slot = &self.lib.interfaces().0[index];
        if let Some(exports) = slot.get() {
            return Some(exports);
        }
        if self.failure.get().is_some() {
            return None;
        }
        match prepare(self.lib, GROUPS[index]) {
            Ok(exports) => Some(slot.get_or_init(|| exports)),
            Err(issue) => {
                let _ = self.failure.set(issue);
                None
            }
        }
    }
}

fn prepare(lib: &Prelude, group: Group) -> Check<Exports> {
    let mut driver = lib.driver()?;
    lib.open_roles(&mut driver, |_| false)?;
    let mut exports = Exports::new();
    for &(path, owner) in group {
        if path == STRINGS {
            driver.load_junction()?;
            driver.load_nondet()?;
        }
        exports.insert(path, driver.infer_interface(path, owner)?);
        if path == STRINGS {
            // String views share the solve, but use distinct method tables.
            for ty in [LINES, REF_LINES, STR_REF, CHAR] {
                exports.insert(
                    ty,
                    Interface {
                        functions: HashMap::new(),
                        methods: driver.interface_methods(ty),
                        columns: Box::default(),
                    },
                );
            }
        }
    }
    Ok(exports)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn loaded(lib: &Prelude) -> usize {
        lib.interfaces()
            .0
            .iter()
            .filter(|slot| slot.get().is_some())
            .count()
    }

    #[test]
    fn simple_script_needs_no_companion_schemes() {
        let lib = Prelude::load_standard().unwrap();
        let script = lib.compile_script("say (6 * 7)".into()).unwrap();
        let mut out = Vec::new();
        script.run(&mut out, 32).unwrap();
        assert_eq!(out, b"42\n");
        assert_eq!(loaded(&lib), 0);
        let q = Lookup::new(&lib).unwrap();
        let list = q.get(LIST).unwrap();
        assert!(list.methods.contains_key("first"));
        assert_eq!(loaded(&lib), 1);
        assert!(std::ptr::eq(list, q.get(LIST).unwrap()));
        assert!(q.get("std::text::path").is_some());
        assert!(q.get("std::text::bytes").is_some());
        assert_eq!(loaded(&lib), 2);
        assert!(q.has_method("replace_once"));
        assert!(q.get(STR_REF).unwrap().methods.contains_key("replace_once"));
        assert!(q.get(STRINGS).is_some());
        assert!(q.get(REF_LINES).is_some());
        assert!(q.get(LINES).is_some());
        assert!(!q.has_method("no_such_companion_method"));
        q.finish().unwrap();
        assert_eq!(loaded(&lib), 3);
    }

    #[test]
    fn a_record_field_does_not_solve_unrelated_companions() {
        let lib = Prelude::load_standard().unwrap();
        let script = lib
            .compile_script("my read x=x.hello\nsay (read {hello:1,})".into())
            .unwrap();
        let mut out = Vec::new();
        script.run(&mut out, 32).unwrap();
        assert_eq!(out, b"1\n");
        assert_eq!(loaded(&lib), 0);
    }

    #[test]
    fn declaration_environments_are_independent_of_request_order() {
        let forward = Prelude::load_standard().unwrap();
        let reverse = Prelude::load_standard().unwrap();
        for (lib, backwards) in [(&forward, false), (&reverse, true)] {
            let q = Lookup::new(lib).unwrap();
            for i in 0..GROUPS.len() {
                let i = if backwards { GROUPS.len() - 1 - i } else { i };
                for interface in q.group(i).unwrap().values() {
                    for name in interface.methods.keys() {
                        assert!(mentions(GROUPS[i], candidates(name)), "{name}");
                    }
                }
            }
            q.finish().unwrap();
        }
        let compare = |lib: &Prelude| {
            let (script, types) = lib
                .inspect_script(
                    r#"our clean(s: str) = s.trim
our first xs = std::data::list::first xs
say (first [clean " ok "])
say (std::int::div 14 2)"#
                        .into(),
                )
                .unwrap();
            let mut out = Vec::new();
            let roots = script.run(&mut out, 32).unwrap();
            (types, roots, out)
        };
        let fresh = Prelude::load_standard().unwrap();
        let expected = compare(&fresh);
        assert_eq!(compare(&forward), expected);
        assert_eq!(compare(&reverse), expected);
    }
}
