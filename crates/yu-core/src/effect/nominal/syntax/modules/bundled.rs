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
            if self.link.programs.contains_key(&module) {
                continue;
            }
            let program = module.load(self.lib)?;
            self.link.args |= program.args;
            self.link.math |= program.math;
            let root = Node::new_root(program.root.clone());
            let id = self.link.scopes.len();
            self.link.programs.insert(module, id);
            self.link.program_roots.insert(root.clone(), id);
            self.collect(None, &root, None, &[])?;
        }
        Ok(())
    }
}
