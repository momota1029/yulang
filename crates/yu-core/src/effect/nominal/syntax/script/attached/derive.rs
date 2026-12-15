//! §6.1–3. Resolve a derive request once, before solving any body.
//! The nominal layout is shared by the solver and specialization.
use super::*;

impl Catalog {
    pub(in super::super) fn derive(&mut self, name: &str, node: &Node) -> Check<()> {
        for clause in node.children().filter(|n| n.kind() == K::DerivesClause) {
            self.derive_clause(name, &clause)?;
        }
        Ok(())
    }

    pub(in super::super) fn derive_clause(&mut self, name: &str, clause: &Node) -> Check<()> {
        for item in clause.children().filter(|n| n.kind() == K::TypeExpression) {
            let role = identifier(&item)?;
            let mut path = item.children();
            let standard = if let Some(first) = path.next() {
                let (module, tail) = linked::member(role, first, path)?;
                module == "std::core::cmp" && identifier(&tail)? == Arithmetic::Eq.role()
            } else {
                self.cmp && !self.roles.contains_key(&role) && role == Arithmetic::Eq.role()
            };
            if !standard {
                continue;
            }
            let layout = Arc::make_mut(self.layouts.get_mut(name).unwrap());
            if layout.equality {
                return Err(error(&item, Cause::Ambiguous(Arithmetic::Eq.role().into())));
            }
            if layout.fields.is_none() || tokens(clause).any(|t| t.kind() == K::ViaKw) {
                return Err(unsupported(clause));
            }
            layout.equality = true;
        }
        Ok(())
    }
}
