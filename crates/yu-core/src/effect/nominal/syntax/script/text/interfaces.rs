//! Demand.exact. Each key is a group of declarations that must be
//! inferred together in its own environment. The inference driver used to
//! prepare a group cannot see any client's interfaces, even on a warm hit.
use super::*;
use std::sync::OnceLock;

type Group = &'static [(&'static str, &'static str)];
const INTS: &str = "std::int";
const GROUPS: &[Group] = &[
    &[(LIST, "list")],
    &[(RESULT, "result")],
    &[("std::data::opt", "opt")],
    &[(INTS, "int")],
    &[(FLOATS, "float")],
    &[("std::data::range", "range")],
    &[(STRINGS, "str")],
    &[("std::text::regex", "regex")],
    // Path calls bytes directly, so their qualified references share schemes.
    &[("std::text::bytes", BYTES), ("std::text::path", PATH)],
];

const STRING_VIEWS: [&str; 4] = [LINES, REF_LINES, STR_REF, CHAR];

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

    fn owner_group(key: &str) -> Option<usize> {
        let path = match key {
            STR_REF | LINES | REF_LINES | CHAR => STRINGS,
            other => other,
        };
        GROUPS
            .iter()
            .position(|group| group.iter().any(|&(p, _)| p == path))
    }

    pub(in super::super) fn get(&self, key: &str) -> Option<&'a Interface> {
        self.group(Self::owner_group(key)?)?.get(key)
    }

    // A proposed selection may be discarded. Do not start a load or
    // record a library error until the ordinary resolver asks for it.
    pub(in super::super) fn loaded(&self, key: &str) -> Option<&'a Interface> {
        self.lib.interfaces().0[Self::owner_group(key)?]
            .get()?
            .get(key)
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
        let built = match GROUPS[index] {
            [(FLOATS, "float")] => float_interface(),
            [(INTS, "int")] => integer_interface(self.lib),
            _ => None,
        };
        if let Some(exports) = built {
            return Some(slot.get_or_init(|| exports));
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

impl Prelude {
    /// Return the checked method on this exact standard companion. Interface
    /// keys are not necessarily source names: str has several view types,
    /// and bytes and path use qualified nominal identities.
    #[cfg(not(target_family = "wasm"))]
    pub fn standard_method_type(
        &self,
        module: &str,
        owner: &str,
        method: &str,
    ) -> Result<Option<String>, Diagnostic> {
        let local = |name: &str| name.rsplit("::").next() == Some(owner);
        let key = GROUPS
            .iter()
            .flat_map(|group| group.iter())
            .find_map(|&(path, ty)| (path == module && local(ty)).then_some(path))
            .or_else(|| {
                STRING_VIEWS
                    .into_iter()
                    .find(|key| module == STRINGS && local(key))
            });
        let (Some(key), Some(lookup)) = (key, Lookup::new(self)) else {
            return Ok(None);
        };
        let ty = lookup
            .get(key)
            .and_then(|interface| interface.methods.get(method))
            .and_then(Option::as_ref)
            .map(|scheme| scheme.to_string());
        lookup.finish()?;
        Ok(ty)
    }
}

// A changed companion outside the checked grammar emits an empty
// table, keeping validation and diagnostics on the ordinary path.
fn float_interface() -> Option<Exports> {
    use rows::floats::FloatMethod;
    const CHECKED: &[FloatMethod] = include!(concat!(env!("OUT_DIR"), "/float_methods.rs"));
    if CHECKED.is_empty() {
        return None;
    }
    let mut methods = HashMap::with_capacity(CHECKED.len());
    for method in CHECKED {
        methods.insert(method.name.to_owned(), Some(method.scheme()?));
    }
    Some(HashMap::from([(
        FLOATS,
        Interface {
            functions: HashMap::new(),
            methods,
            columns: Box::default(),
        },
    )]))
}

fn integer_interface(lib: &Prelude) -> Option<Exports> {
    let functions = rows::integers::checked(lib)?;
    Some(HashMap::from([(
        INTS,
        Interface {
            functions,
            methods: HashMap::new(),
            columns: Box::default(),
        },
    )]))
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
            for ty in STRING_VIEWS {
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

    #[test]
    fn built_float_interfaces_match_the_independent_source_check() {
        let lib = Prelude::load_standard().unwrap();
        let built = float_interface().unwrap().remove(FLOATS).unwrap();
        let mut checked = prepare(&lib, &[(FLOATS, "float")])
            .unwrap()
            .remove(FLOATS)
            .unwrap();
        assert!(built.functions.is_empty() && checked.functions.is_empty());
        assert!(built.columns.is_empty() && checked.columns.is_empty());
        for (name, scheme) in built.methods {
            let original = checked.methods.remove(&name).unwrap().unwrap();
            Scheme::compare_scalar(&name, scheme.unwrap(), original);
        }
        assert!(checked.methods.is_empty());
    }

    mod scalar {
        include!(concat!(env!("CARGO_MANIFEST_DIR"), "/build/scalar.rs"));
    }

    mod checker {
        include!(concat!(env!("CARGO_MANIFEST_DIR"), "/build/floats.rs"));
    }

    #[test]
    fn the_build_checker_rejects_changed_calls_and_binders_as_a_group() {
        use yu_syntax::{parse_file, scan_header};
        let source = include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../lib/std/float.yu"
        ));
        let check = |s: &str| {
            let text: Arc<str> = s.into();
            let parsed = parse_file(text.clone(), Arc::new(scan_header(text)), Arc::default());
            checker::compile(&Node::new_root(parsed.green().clone()))
        };
        assert!(check(source).is_some());
        for (before, after) in [
            ("float_sqrt x", "float_sin x"),
            ("float_pow x y", "float_pow y x"),
            ("float_pow x y", "float_pow x"),
            ("x.pow (y: float)", "x.pow (y: int)"),
            ("x.pow (y: float)", "x.pow (x: float)"),
            ("pub x.round", "pub x.ceil"),
            ("pub type float", "pub type int"),
        ] {
            assert!(check(&source.replace(before, after)).is_none(), "{after}");
        }
    }

    #[test]
    fn the_built_float_group_preserves_calls_and_argument_diagnostics() {
        let regular = Prelude::load_standard().unwrap();
        let i = GROUPS
            .iter()
            .position(|g| *g == [(FLOATS, "float")])
            .unwrap();
        let original = prepare(&regular, GROUPS[i]).unwrap();
        assert!(regular.interfaces().0[i].set(original).is_ok());
        let observe = |lib: &Prelude| {
            let (script, types) = lib.inspect_script(
                "our root x = x.sqrt\nsay: (root 4.0, (3.0).pow 2, (1.0).atan2 0.0, (2.5).round)".into()
            ).unwrap();
            let mut out = Vec::new();
            script.run(&mut out, 128).unwrap();
            let issue = lib
                .inspect_script(r#"say: (3.0).pow "bad""#.into())
                .err()
                .unwrap();
            (types, out, issue.cause, issue.range)
        };
        let built = Prelude::load_standard().unwrap();
        assert_eq!(observe(&built), observe(&regular));
        assert!(built.interfaces().0[i].get().is_some());
    }

    mod integer_checker {
        include!(concat!(env!("CARGO_MANIFEST_DIR"), "/build/integers.rs"));
    }

    #[test]
    fn built_integer_interfaces_match_the_independent_source_check() {
        let lib = Prelude::load_standard().unwrap();
        let built = integer_interface(&lib).unwrap().remove(INTS).unwrap();
        let mut checked = prepare(&lib, &[(INTS, "int")])
            .unwrap()
            .remove(INTS)
            .unwrap();
        assert!(built.methods.is_empty() && checked.methods.is_empty());
        assert!(built.columns.is_empty() && checked.columns.is_empty());
        for (name, scheme) in built.functions {
            let original = checked.functions.remove(&name).unwrap();
            Scheme::compare_scalar(&name, scheme, original);
        }
        assert!(checked.functions.is_empty());
    }

    #[test]
    fn integer_checker_requires_all_primitive_arguments_and_operators() {
        use yu_syntax::{parse_file, scan_header};
        let lib = Prelude::load_standard().unwrap();
        let source = include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../lib/std/int.yu"));
        let check = |s: &str| {
            let text: Arc<str> = s.into();
            let parsed = parse_file(
                text.clone(),
                Arc::new(scan_header(text)),
                lib.syntax.clone(),
            );
            integer_checker::compile(&Node::new_root(parsed.green().clone()))
        };
        assert!(check(source).is_some());
        for (before, after) in [
            ("int_div x y", "int_mod x y"),
            ("int_mod x y", "int_mod y x"),
            ("x: int", "x: float"),
            ("y: int", "x: int"),
            ("x * y", "x * x"),
            ("x + y", "x / y"),
            ("not (x < y)", "not (x > y)"),
            ("pub lt", "pub gt"),
            ("pub mul", "my mul"),
        ] {
            assert!(check(&source.replace(before, after)).is_none(), "{after}");
        }
    }

    #[test]
    fn integer_group_requires_the_resolved_prelude_operators() {
        let mut lib = Prelude::load_standard().unwrap();
        Arc::make_mut(&mut lib.infix).remove("+");
        assert!(integer_interface(&lib).is_none());
        let mut lib = Prelude::load_standard().unwrap();
        Arc::make_mut(&mut lib.not).remove("not");
        assert!(integer_interface(&lib).is_none());
    }

    #[test]
    fn the_built_integer_group_preserves_results_and_bad_argument_spans() {
        let regular = Prelude::load_standard().unwrap();
        let i = GROUPS.iter().position(|g| *g == [(INTS, "int")]).unwrap();
        let original = prepare(&regular, GROUPS[i]).unwrap();
        assert!(regular.interfaces().0[i].set(original).is_ok());
        let observe = |lib: &Prelude| {
            let (script, types) = lib.inspect_script(
                "our plus n = std::int::add n 3\nsay: (plus 4, std::int::ge 8 7, std::int::div 7 3)".into()
            ).unwrap();
            let mut out = Vec::new();
            script.run(&mut out, 128).unwrap();
            let issues = [
                "our unused x = std::int::mul x 0.5",
                "say: std::int::mod false 3",
                "say: std::int::le 5 false",
            ]
            .map(|source| {
                let issue = lib.inspect_script(source.into()).err().unwrap();
                (issue.cause, issue.range)
            });
            (types, out, issues)
        };
        let built = Prelude::load_standard().unwrap();
        assert_eq!(observe(&built), observe(&regular));
        assert!(built.interfaces().0[i].get().is_some());
    }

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
