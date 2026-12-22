//! §5.7, §8.4. Generated arms use the same identities as the executable
//! template. Their arguments are computations and only visible sends match.
use super::*;

pub(super) fn head(d: &Driver<'_>, name: &str, site: &Node) -> Option<Head> {
    let parent = d.effects.catalog.error_parent(name)?;
    let (_, 0) = d.effects.catalog.family(name, site)? else {
        return None;
    };
    Some(Head {
        owner: Nominal::Error {
            parent,
            unary: false,
        },
        name: name.into(),
        layout: None,
    })
}

impl Source<'_, '_> {
    pub(super) fn error_helper(
        &mut self,
        handler: effects::ErrorHandler<'_>,
        site: &Node,
    ) -> Option<Id> {
        let catalog = &self.d.effects.catalog;
        let input = self.g.port();
        let action = self.g.row();
        let latent = self.g.row();
        let mut parents = Vec::new();
        let mut names = Vec::new();
        let mut keys = Vec::new();
        for id in handler
            .direct
            .iter()
            .copied()
            .chain(handler.imports.iter().map(|&(id, _)| id))
        {
            let op = catalog.error_op(id);
            if !parents.contains(&op.parent) {
                parents.push(op.parent);
                names.push(op.name.to_string());
            }
            keys.push((op.parent, op.op));
        }
        keys.sort_unstable();
        self.g.computations.insert(input, action);
        self.g.opened.insert(
            action,
            Grant {
                permission: Permission::Only(parents),
                names,
                keys: keys.clone().into(),
            },
        );
        self.g.residual(action, keys, latent);
        let value = self.g.forced_value(input);
        let result = if let Some(name) = handler.wrap {
            let owner = self.d.lib.exports.owner("result")?;
            let item = self.g.literal(Bound::NEVER);
            let err = self.g.variant(head(self.d, name, site)?, item, true);
            self.g.enumeration(owner, "result", &[value, err], true)
        } else {
            for &(_, via) in handler.imports {
                self.g.emit(catalog.error_op(via), latent);
            }
            value
        };
        Some(self.g.arrow(input, result, latent))
    }
}
