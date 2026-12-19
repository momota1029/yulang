//! Entry and bundled preambles may open executable standard modules.
//! Use normal declaration slots and glob resolution for their values.
use super::*;

pub(super) fn request(item: &Node) -> Option<ScriptModule> {
    if item.kind() != K::UseDeclaration || reexports::visibility(item).is_some() {
        return None;
    }
    imports::Request::parse(item).ok()?.program()
}

impl imports::Request {
    // Exclusions filter the opened bindings, not the module dependency.
    pub(super) fn program(&self) -> Option<ScriptModule> {
        if self.glob.is_none() || self.names.first()?.as_str() != "std" {
            return None;
        }
        ScriptModule::resolve(&self.names.join("::"))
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
    pub(in super::super) fn in_typeset(&self, site: &Node) -> bool {
        self.programs.get(&ScriptModule::Typeset).is_some_and(|id| {
            site.ancestors()
                .last()
                .and_then(|root| self.program_roots.get(&root))
                == Some(id)
        })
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
    pub(super) fn load_programs(&mut self, root: &Node) -> Result<(), Diagnostic> {
        let mut requests = root.children().filter_map(|item| request(&item)).peekable();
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
        let mut explicit_mark = false;
        for module in requests {
            explicit_mark |= module == ScriptModule::Mark;
            self.load_program(module)?;
        }
        // A package may itself use Mark. Only an explicit opening in
        // the entry (possibly with exclusions) replaces its prelude.
        if !explicit_mark
            && self.link.entry.as_ref() == Some(root)
            && self.link.programs.contains_key(&ScriptModule::Typeset)
        {
            let from = self.load_program(ScriptModule::Mark)?;
            self.link.install_glob(self.lib, 0, from, &HashSet::new())?;
        }
        Ok(())
    }

    fn load_program(&mut self, module: ScriptModule) -> Result<usize, Diagnostic> {
        if let Some(&id) = self.link.programs.get(&module) {
            return Ok(id);
        }
        let program = module.load(self.lib)?;
        self.link.args |= program.args;
        self.link.math |= program.math;
        let root = Node::new_root(program.root.clone());
        let id = self.link.scopes.len();
        self.link.programs.insert(module, id);
        self.link.program_roots.insert(root.clone(), id);
        self.collect(None, &root, None, &Sites::default())
    }
}
