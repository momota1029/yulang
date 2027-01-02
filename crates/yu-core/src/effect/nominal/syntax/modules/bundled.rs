//! Entry and bundled preambles may open executable standard modules.
//! Use normal declaration slots and import resolution for their values.
use super::*;

pub(super) fn request(item: &Node) -> Option<ScriptModule> {
    if item.kind() != K::UseDeclaration || reexports::visibility(item).is_some() {
        return None;
    }
    imports::Request::parse(item).ok()?.program()
}

impl imports::Request {
    // §2.4. The path determines the dependency. The import pass then
    // selects individual names, aliases or a (possibly filtered) glob.
    pub(super) fn program(&self) -> Option<ScriptModule> {
        if self.route.is_some() || self.names.first()?.as_str() != "std" {
            return None;
        }
        ScriptModule::resolve(&self.names.join("::"))
    }
}

impl PathScope<'_> {
    pub(in super::super) fn has_program(self, head: &Node) -> bool {
        !self.link.programs.is_empty()
            && ScriptModule::qualified(head).is_some_and(|m| self.link.programs.contains_key(&m))
    }
}

impl At<'_> {
    pub(in super::super) fn program(self) -> Option<ScriptModule> {
        let owner = self.link.owners[self.position];
        self.link
            .programs
            .iter()
            .find_map(|(&module, &id)| (owner == id).then_some(module))
    }
}

impl Link {
    // §2.4, §6.4. Loading a caller also registers its universal role
    // defaults. In a bundled body only the defining program, its glob
    // imports and the prelude can supply such a method.
    pub(in super::super) fn bundled_default_visible(&self, site: &Node, body: &Node) -> bool {
        if self.program_roots.is_empty() {
            return true;
        }
        let Some(&reader) = site
            .ancestors()
            .last()
            .and_then(|root| self.program_roots.get(&root))
        else {
            return true;
        };
        let Some(origin) = self.header_owner(body) else {
            return true;
        };
        reader == origin
            || self
                .cast_imports
                .iter()
                .any(|i| i.owner == reader && i.from == origin)
    }

    pub(in super::super) fn in_typeset(&self, site: &Node) -> bool {
        self.programs.get(&ScriptModule::Typeset).is_some_and(|id| {
            site.ancestors()
                .last()
                .and_then(|root| self.program_roots.get(&root))
                == Some(id)
        })
    }

    pub(in super::super) fn preamble_ids(&self) -> Vec<usize> {
        self.preamble.opened.iter().map(|h| *h as usize).collect()
    }

    pub(in super::super) fn program_ids(&self) -> Vec<(usize, usize)> {
        let mut ids: Vec<_> = self
            .programs
            .iter()
            .map(|(&module, &owner)| (owner, module as usize))
            .collect();
        ids.sort_unstable();
        ids
    }

    // Retain the lexical position even of a program with no functions.
    pub(in super::super) fn program_order(&self) -> Vec<(usize, Node)> {
        let mut order: Vec<_> = self
            .program_roots
            .iter()
            .map(|(n, i)| (*i, n.clone()))
            .collect();
        order.sort_unstable_by_key(|(i, _)| *i);
        order
    }

    #[cfg(not(target_family = "wasm"))]
    pub(in super::super) fn documentation_program(&self, root: &Node) -> Option<ScriptModule> {
        let id = self.program_roots.get(root)?;
        self.programs
            .iter()
            .find_map(|(&module, owner)| (owner == id).then_some(module))
    }

    // Test the declaration tree itself. Importing a bundled program
    // does not grant its private primitives to the importing file.
    pub(in super::super) fn in_bundled_program(&self, site: &Node) -> bool {
        site.ancestors()
            .last()
            .is_some_and(|root| self.program_roots.contains_key(&root))
    }
}

impl Loader<'_> {
    pub(super) fn load_programs(
        &mut self,
        root: &Node,
        qualified: &[ScriptModule],
    ) -> Result<(), Diagnostic> {
        let mut requests = root
            .children()
            .filter_map(|item| request(&item))
            .chain(qualified.iter().copied())
            .peekable();
        if requests.peek().is_none() {
            return Ok(());
        }
        // The module namespace is file-wide, even for a later declaration.
        for item in root.children() {
            if item.kind() == K::ModDeclaration && identifier(&item).as_deref() == Ok("std")
                || file_import(&item)
                    .and_then(|tree| tree.first_child())
                    .is_some_and(|path| tokens(&path).next().is_some_and(|t| t.text() == "std"))
            {
                return Ok(());
            }
        }
        for module in requests {
            self.load_program(module)?;
        }
        Ok(())
    }

    fn load_program(&mut self, module: ScriptModule) -> Result<usize, Diagnostic> {
        if let Some(&id) = self.link.programs.get(&module) {
            return Ok(id);
        }
        let program = module.load(self.lib)?;
        self.link.args |= program.args;
        self.link.float_rows |= program.float_rows;
        self.link.hdf5 |= program.hdf5;
        self.link.read_stream |= program.read_stream;
        self.link.math |= program.math;
        let root = Node::new_root(program.root.clone());
        let id = self.link.scopes.len();
        self.link.programs.insert(module, id);
        self.link.program_roots.insert(root.clone(), id);
        let sites = Sites {
            programs: program.programs.clone(),
            control_names: program.control_names,
            needs_site_checks: program.needs_site_checks,
            pattern_type_starts: program.pattern_type_starts.clone(),
            parser_actions: program.parser_actions,
            ..Default::default()
        };
        self.collect(None, &root, None, &sites)
    }
}
