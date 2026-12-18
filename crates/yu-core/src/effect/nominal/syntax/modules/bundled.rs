//! Entry and bundled preambles may open executable standard modules.
//! Use normal declaration slots and glob resolution for their values.
use super::*;

pub(super) fn request(item: &Node) -> Option<ScriptModule> {
    if item.kind() != K::UseDeclaration || reexports::visibility(item).is_some() {
        return None;
    }
    ScriptModule::resolve(&super::super::declarations::glob(item).ok()?)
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
        for module in requests {
            self.load_program(module)?;
        }
        // Article loads Typeset transitively. Open the document prelude
        // only in the entry scope, never inside its own dependencies.
        if self.link.entry.as_ref() == Some(root)
            && self.link.programs.contains_key(&ScriptModule::Typeset)
            && !self.link.programs.contains_key(&ScriptModule::Mark)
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
