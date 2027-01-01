//! Load console and display declarations before checking the script.
use super::*;

impl Prelude {
    fn empty_driver(&self) -> Driver<'_> {
        Driver {
            cps: None,
            lib: self,
            interfaces: None,
            #[cfg(test)]
            prerequisite_reports: Vec::new(),
            #[cfg(test)]
            dictionary_calls: Vec::new(),
            #[cfg(test)]
            method_reports: Vec::new(),
            types: super::super::declarations::Scope::child(self.exports.clone()),
            library: Default::default(),
            link: None,
            may_use_any: false,
            selections: None,
            entry: None,
            cells: Default::default(),
            publish: Vec::new(),
            globals: Env::default(),
            deferred: None,
            missed_slot: Default::default(),
            with_plans: Default::default(),
            decisions: Default::default(),
            parameters: Default::default(),
            checked_scalar_bindings: Default::default(),
            annotations: Default::default(),
            calls: None,
            scalar_calls: Default::default(),
            records: Default::default(),
            record_arms: Default::default(),
            tagged_product_annotations: Default::default(),
            chains: Default::default(),
            single_arms: Default::default(),
            branches: None,
            strings: Default::default(),
            statements: Default::default(),
            body_reads: Default::default(),
            evidence: None,
            render_code: None,
            shapes: Shapes::default(),
            attached: attached::Catalog::default(),
            methods: bindings::Methods::default(),
            sleeping: Default::default(),
            bundled: Default::default(),
            casts: Default::default(),
            writer: None,
            uses: Vec::new(),
            depth: 0,
            region: None,
            next_cell: 0,
            cell_planning: None,
            weak: Default::default(),
            stored: Default::default(),
            effects: Default::default(),
            layouts: Default::default(),
            list_roots: Vec::new(),
            list_links: Vec::new(),
            arrays: Default::default(),
            junction: None,
            loops: None,
            conditions: Vec::new(),
            labels: Vec::new(),
            steps: Vec::new(),
        }
    }

    pub(super) fn driver(&self) -> Check<Driver<'_>> {
        let mut d = self.empty_driver();
        let console = self.bundled(super::super::prelude::Module::Console)?;
        d.effects
            .catalog
            .console(&console, &d.types, self.exports.acts.len())?;
        for item in console.children().skip(1) {
            d.declare(&item)?;
        }
        let fmt = self.bundled(super::super::prelude::Module::Format)?;
        let mut roles = std::collections::HashSet::new();
        for declaration in fmt.children() {
            let [head, body] = super::super::children(
                &declaration,
                [K::TypeExpression, K::IndentedStatementBlock],
            )?;
            let method = rows::Formatting::method;
            if declaration.kind() != K::RoleDeclaration {
                return Err(unsupported(&declaration));
            }
            for stmt in body.children().filter(|n| n.kind() == K::Statement) {
                let item = one(&stmt, K::BindingStatement)?;
                if item.children().any(|n| n.kind() == K::BindingBody) {
                    d.method(&item, "", None)?;
                } else {
                    let (pat, _) = super::super::acts::member_parts(&item, &[K::PubKw])?;
                    let [_, field, ann] = super::super::children(
                        &pat,
                        [
                            K::IdentifierPattern,
                            K::PatternFieldTail,
                            K::PatternTypeAnnotation,
                        ],
                    )?;
                    let role = method(&identifier(&field)?).ok_or_else(|| unsupported(&field))?;
                    if identifier(&head)? != role.role()
                        || !roles.insert(role)
                        || identifier(&one(&ann, K::TypeExpression)?)? != "str"
                    {
                        return Err(unsupported(&item));
                    }
                }
            }
        }
        if roles.len() != 2 {
            return Err(unsupported(&fmt));
        }
        // Only bundled definitions exist at this point. Reuse their
        // immutable schemes in source order, never the per-image nodes.
        let mut definitions: Vec<_> = d
            .globals
            .names
            .values()
            .filter_map(Data::row_definition)
            .chain(d.methods.values())
            .cloned()
            .collect();
        definitions.sort_unstable_by_key(|f| (f.receiver.is_some(), f.body.text_range().start()));
        d.infer_library(&definitions, Some(&self.schemes().console))?;
        d.bundled.import_console(console, fmt, &d.globals);
        Ok(d)
    }
}

// PreparedDeclarations.exact. Only the singleton standard prelude has
// this fixed prefix. Keep Rowan nodes on their owning thread. In
// particular, never store a script's scope, aliases, code or VM state.
struct Prefix {
    globals: Env,
    catalog: effects::Catalog,
    methods: bindings::Methods,
    bundled: text::Modules,
    display: rustc_hash::FxHashSet<Node>,
    junction: Option<junction::Family>,
}

thread_local! {
    static STANDARD: std::cell::OnceCell<Prefix> = const { std::cell::OnceCell::new() };
}

impl Prelude {
    pub(super) fn script_driver(&self, imports: impl Fn(&str) -> bool + Copy) -> Check<Driver<'_>> {
        let standard = self.standard_entry
            && self.standard_junction
            && self.standard_nondet
            && std::ptr::eq(self, Self::standard()?);
        if standard
            && let Some(mut d) = STANDARD.with(|cell| {
                let prefix = cell.get()?;
                let mut d = self.empty_driver();
                d.globals = prefix.globals.clone();
                d.effects.catalog = prefix.catalog.clone();
                d.methods = prefix.methods.clone();
                d.bundled = prefix.bundled.standard_exports();
                d.decisions.display_plans = prefix.display.clone();
                d.junction = prefix.junction.clone();
                Some(d)
            })
        {
            self.open_roles(&mut d, imports)?;
            return Ok(d);
        }
        let mut d = self.driver()?;
        self.open_roles(&mut d, imports)?;
        if self.standard_junction || imports("std::control::junction") {
            d.load_junction()?;
        }
        if self.standard_nondet || imports("std::control::nondet") {
            d.load_nondet()?;
        }
        if standard && d.reusable_prefix() {
            STANDARD.with(|cell| {
                cell.get_or_init(|| Prefix {
                    globals: d.globals.clone(),
                    catalog: d.effects.catalog.clone(),
                    methods: d.methods.clone(),
                    bundled: d.bundled.standard_exports(),
                    display: d.decisions.display_plans.clone(),
                    junction: d.junction.clone(),
                });
            });
        }
        Ok(d)
    }
}

impl Driver<'_> {
    fn reusable_prefix(&self) -> bool {
        // A polymorphic image entry, a captured handler, or a weak
        // binding needs fresh allocation, even if its type is known.
        let frozen = |f: &Rc<bindings::Definition>| {
            f.inferred.get().is_some() && f.scheme.is_none() && f.entry.is_none()
        };
        self.cells.is_empty()
            && self.steps.is_empty()
            && !self.stored.active()
            && self.decisions.local_groups.is_empty()
            && self.decisions.call_plans.is_empty()
            && self.decisions.field_checks.is_empty()
            && self.decisions.reference_checks.is_empty()
            && self.decisions.binding_arrows.is_empty()
            && self.decisions.float_cells.is_empty()
            && self.decisions.column_plans.is_empty()
            && self.decisions.buffered_plans.is_empty()
            && self.decisions.method_plans.is_empty()
            && self.decisions.representations.is_empty()
            && self.decisions.representation_calls.is_empty()
            && self.decisions.fixed_roles.is_empty()
            && self.decisions.keyed_plans.is_empty()
            && self.methods.values().all(frozen)
            && self.globals.names.values().all(|value| match value {
                Data::Function(f) => frozen(f),
                Data::Handler(t, None) => t.definition.is_none(),
                Data::Operation(..) => true,
                _ => false,
            })
    }
}

#[test]
fn standard_prefix_is_reused_without_caller_state() {
    let p = Prelude::standard().unwrap();
    let first = p.script_driver(|_| false).unwrap();
    assert!(first.reusable_prefix());
    let mut second = p.script_driver(|_| false).unwrap();
    assert_eq!(
        second.decisions.display_plans,
        first.decisions.display_plans
    );
    let def = |d: &Driver<'_>, name: &str| d.globals.names[name].row_definition().unwrap().clone();
    for name in ["say", "any", "each"] {
        assert!(Rc::ptr_eq(&def(&first, name), &def(&second, name)));
    }
    second.globals.names = Default::default();
    second.methods = Default::default();
    let third = p.script_driver(|_| false).unwrap();
    assert_eq!(first.globals.names.len(), third.globals.names.len());
    assert_eq!(
        first.methods.values().count(),
        third.methods.values().count()
    );
    assert!(third.cells.is_empty());
    let other = p.clone();
    let local = other.script_driver(|_| false).unwrap();
    // The clone shares the green syntax tree, but its definitions
    // still belong to a separately prepared module.
    assert!(!Rc::ptr_eq(&def(&local, "each"), &def(&third, "each")));
    let src =
        "our choose xs = each xs\nsay 42\n((choose [1,2]).list, if any [false,true]: 1 else: 0)";
    let observe = |lib: &Prelude| {
        let (program, types) = lib.inspect_script(src.into()).unwrap();
        let mut out = Vec::new();
        let roots = program.run(&mut out, 128).unwrap();
        (types, roots, out)
    };
    let expected = observe(&other);
    assert_eq!(observe(p), expected);
    p.compile_script("my each x = x\nmy any x = x\neach false".into())
        .unwrap();
    assert!(p.inspect_script("our bad () : int = true".into()).is_err());
    assert_eq!(observe(p), expected);
}
