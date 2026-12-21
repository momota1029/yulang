//! Borrow resolved declaration identities from the checker in the
//! ordinary CLI only. A spelling by itself grants no host capability.
use super::*;
use crate::recursive::branch::handlers::{ArgSource, HostOp};
use terminal::Action;

impl Compiler<'_> {
    pub(super) fn terminal(
        &mut self,
        owner: &str,
        label: &str,
        site: &Node,
    ) -> Check<Option<(usize, HostOp)>> {
        let Some(catalog) = self.catalog else {
            return Ok(None);
        };
        let Some(id) = catalog.operation(owner, label, site)? else {
            return Ok(None);
        };
        let Some(op) = catalog.terminal(id) else {
            return Ok(None);
        };
        let family = match op {
            HostOp::Arguments(ArgSource::Program) => "args",
            HostOp::Clock => "clock",
            _ => return Err(unsupported(site)),
        };
        // A callback grant uses the short name. Decline collisions
        // with a local act instead of accidentally sharing its grant.
        if self.operations.contains_key(family)
            || catalog.operation(family, label, site)? != Some(id)
        {
            return Err(unsupported(site));
        }
        if let Some(&key) = self.terminals.get(&id) {
            return Ok(Some((key, op)));
        }
        let key = self.p.parents.len();
        let parent = self.parent(family);
        self.p.parents.push(parent);
        self.p.ports.push(Port {
            argument: None,
            reply: None,
        });
        self.terminals.insert(id, key);
        Ok(Some((key, op)))
    }

    pub(super) fn request(&mut self, owner: &str, label: &str, site: &Node) -> Check<Option<Src>> {
        let Some((key, op)) = self.terminal(owner, label, site)? else {
            return Ok(None);
        };
        if self.p.terminals.actions.contains_key(&key) {
            return Ok(Some(Src::Operation(key as u32)));
        }
        let action = match op {
            HostOp::Arguments(ArgSource::Program) => Action::Arguments,
            HostOp::Clock => {
                let layout = self.layout(site, "std::time::instant")?;
                if layout.keys.len() != 1 || layout.keys[0].as_ref() != "epoch_nanos" {
                    return Err(unsupported(site));
                }
                self.fields.insert("epoch_nanos".into());
                Action::Clock(layout)
            }
            _ => return Err(unsupported(site)),
        };
        self.p.terminals.actions.insert(key, action);
        Ok(Some(Src::Operation(key as u32)))
    }
}
