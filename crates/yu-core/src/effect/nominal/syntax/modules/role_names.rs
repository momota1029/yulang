//! §2.2, §6.3. A written role premise needs permission to name the role
//! in the module that wrote the premise, not in a later caller.
use super::*;

#[derive(Default)]
pub(super) struct Restricted(HashMap<String, Reach>);

enum Reach {
    Module(usize),
    Band(usize),
}

impl Restricted {
    pub(super) fn record(&mut self, declaration: &Node, owner: usize) -> Result<(), Diagnostic> {
        let reach = match reexports::declared(declaration) {
            Some(true) => return Ok(()),
            Some(false) => Reach::Band(owner),
            None => Reach::Module(owner),
        };
        let head = declaration
            .first_child()
            .filter(|n| n.kind() == K::TypeExpression)
            .ok_or_else(|| unsupported(declaration))?;
        self.0.insert(identifier(&head)?, reach);
        Ok(())
    }
}

impl Link {
    pub fn can_name_role(&self, name: &str, goal: &Node) -> bool {
        let Some(reach) = self.role_names.0.get(name) else {
            return true;
        };
        self.declaring_source_scope(goal)
            .is_some_and(|reader| match *reach {
                Reach::Band(owner) => !self.crosses_band(owner, reader),
                Reach::Module(owner) => {
                    std::iter::successors(Some(reader), |&i| self.scopes[i].parent)
                        .any(|i| i == owner)
                }
            })
    }
}
