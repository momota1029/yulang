//! §§2.1–4. All declarations in a linked stream have immutable keys.
//! Install function headers and simple literal bindings together, so
//! intervening initializers do not split a recursive component. Computed
//! bindings and observations still run in the original evaluation order.
use super::super::{children, expressions::strip, modules};
use super::*;

pub(super) type Headers = Vec<Option<(Option<String>, Data)>>;

impl Driver<'_> {
    pub(super) fn implicit_namespace(&self, name: &str) -> bool {
        self.effects.catalog.arity(name).is_some()
            || self.effects.catalog.hosts.contains_key(name)
            || self.types.declared_type(name)
            || self.junction.as_ref().is_some_and(|a| a.name == name)
    }

    // A module may shadow an implicit path. Otherwise let constructors,
    // host operations and effects keep their ordinary path resolution.
    pub(super) fn module_path(
        &self,
        position: Option<usize>,
        name: &str,
        next: &Node,
    ) -> Option<modules::At<'_>> {
        let at = self.link?.at(position?);
        if name == "builtin"
            || !at.has_module(name)
                && (self.implicit_namespace(name)
                    || name == "std" && identifier(next).as_deref() == Ok("text"))
        {
            return None;
        }
        Some(at)
    }

    pub(super) fn linked_headers(&mut self, items: &[Node]) -> Check<Headers> {
        let Some(link) = self.link else {
            return Ok(Vec::new());
        };
        let mut headers = Vec::with_capacity(items.len());
        let mut open = Vec::new();
        for (i, item) in items.iter().enumerate() {
            if item.kind() != K::BindingStatement {
                headers.push(None);
                continue;
            }
            let at = link.at(i);
            let (name, value) = if modules::function(item) {
                self.binding(&mut Env::at(Some(i)), item, None)
                    .map_err(|e| link.locate(item, e))?
            } else if let Some(literal) = self
                .linked_literal(item)
                .map_err(|e| link.locate(item, e))?
            {
                literal
            } else {
                headers.push(None);
                continue;
            };
            let label = exports::public_name(item, &name, Some(at));
            if let Some(f) = value.row_definition()
                && (label.is_some() || matches!(value, Data::Function(_)))
            {
                open.push(f.clone());
            }
            self.globals.insert(at.key(), value.clone());
            headers.push(Some((label, value)));
        }
        self.infer_rows(&mut open)?;
        Ok(headers)
    }

    // Use the same scalar literal classification as the ordered path.
    // Keep annotated and nontrivial bindings on the ordinary checker.
    fn linked_literal(&self, item: &Node) -> Check<Option<(String, Data)>> {
        let [head, body] = children(item, [K::BindingHeader, K::BindingBody])?;
        let pattern = one(&head, K::Pattern)?;
        let Ok(binder) = single(&pattern) else {
            return Ok(None);
        };
        if binder.kind() != K::IdentifierPattern || tokens(&binder).count() != 1 {
            return Ok(None);
        }
        let Ok(name) = identifier(&binder) else {
            return Ok(None);
        };
        let Ok(rhs) = strip(&single(&body)?) else {
            return Ok(None);
        };
        Ok(self.lib.forward(&rhs)?.map(|v| (name, Data::literal(v))))
    }
}
