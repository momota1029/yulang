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
            with_plans: Default::default(),
            local_groups: Default::default(),
            call_plans: Default::default(),
            column_plans: Default::default(),
            buffered_plans: Default::default(),
            method_plans: Default::default(),
            display_plans: Default::default(),
            keyed_plans: Default::default(),
            shapes: HashMap::new(),
            attached: attached::Catalog::default(),
            methods: HashMap::new(),
            bundled: Default::default(),
            casts: Default::default(),
            depth: 0,
            region: Rc::new(()),
            next_cell: 0,
            reference_keys: Default::default(),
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
                    d.method(&item, "")?;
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
