//! Load console and display declarations before checking the script.
use super::*;

impl Prelude {
    pub(super) fn driver(&self) -> Check<Driver<'_>> {
        let mut d = Driver {
            lib: self,
            #[cfg(test)]
            prerequisite_reports: Vec::new(),
            #[cfg(test)]
            dictionary_calls: Vec::new(),
            #[cfg(test)]
            method_reports: Vec::new(),
            types: super::super::declarations::Scope::child(self.exports.clone()),
            library: Default::default(),
            link: None,
            cells: Vec::new(),
            publish: Vec::new(),
            globals: Env::default(),
            local_groups: Default::default(),
            call_plans: Default::default(),
            buffered_plans: Default::default(),
            method_plans: Default::default(),
            display_plans: Default::default(),
            keyed_plans: Default::default(),
            shapes: HashMap::new(),
            attached: attached::Catalog::default(),
            methods: HashMap::new(),
            bundled: Default::default(),
            casts: HashMap::new(),
            depth: 0,
            region: Rc::new(()),
            next_cell: 0,
            weak: Default::default(),
            stored: Default::default(),
            effects: Default::default(),
            layouts: Default::default(),
            list_writers: Default::default(),
            list_tags: Default::default(),
            list_links: Vec::new(),
            junction: None,
            loops: None,
            conditions: Vec::new(),
            labels: Vec::new(),
            steps: Vec::new(),
        };
        let console = self.bundled(super::super::prelude::Module::Console)?;
        d.effects
            .catalog
            .console(&console, &d.types, self.exports.acts.len())?;
        for item in console.children().skip(1) {
            d.declare(&item)?;
        }
        let fmt = self.bundled(super::super::prelude::Module::Format)?;
        let display = one(&fmt, K::RoleDeclaration)?;
        let body = display.last_child().ok_or_else(|| unsupported(&display))?;
        for stmt in body.children().filter(|n| n.kind() == K::Statement) {
            let item = one(&stmt, K::BindingStatement)?;
            if item.children().any(|n| n.kind() == K::BindingBody) {
                d.method(&item, "")?;
            }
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
        let cache = self.console_schemes();
        if let Some(schemes) = cache.get() {
            for (f, scheme) in definitions.iter().zip(schemes) {
                let _ = f.inferred.set(scheme.clone());
            }
        } else {
            d.infer_rows(&mut definitions.clone())?;
            if let Some(schemes) = definitions
                .iter()
                .map(|f| f.inferred.get().cloned())
                .collect::<Option<_>>()
            {
                let _ = cache.set(schemes);
            }
        }
        d.bundled.import_console(console, fmt, &d.globals);
        Ok(d)
    }
}
