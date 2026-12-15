//! The two root policies share the same imported operation identities.
//! A nearer visible handler still receives the ordinary packet.
use super::*;

impl Driver<'_> {
    pub(in super::super) fn load_testing(&mut self, module: Node, test: bool) -> Check<()> {
        let act = module
            .children()
            .find(|n| n.kind() == K::ActDeclaration)
            .ok_or_else(|| unsupported(&module))?;
        let head = act.first_child().ok_or_else(|| unsupported(&act))?;
        let owner = identifier(&head)?;
        self.effects
            .catalog
            .declare(&act, &self.types, self.lib.exports.acts.len(), None)?;
        self.effects
            .catalog
            .publish_imports(&module, "std::testing");
        let mut checks = Vec::new();
        for item in module
            .children()
            .filter(|n| n.kind() == K::BindingStatement)
        {
            let (name, check) = self.binding(&mut Env::default(), &item, None)?;
            let key = name
                .strip_prefix("check_")
                .ok_or_else(|| unsupported(&item))?;
            let operation = self
                .effects
                .catalog
                .operation(&owner, key, &head)?
                .ok_or_else(|| unsupported(&item))?;
            if test {
                checks.push(
                    check
                        .row_definition()
                        .ok_or_else(|| unsupported(&item))?
                        .clone(),
                );
            }
            self.effects
                .testing
                .insert(operation, test.then_some(check));
        }
        self.infer_rows(&mut checks)
    }
}
