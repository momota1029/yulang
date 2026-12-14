//! §5.1–5.2. A send must supply the declared fields. The handler
//! sees exactly those fields, in the declaration's order, even if no
//! request reaches it. See Fresh.Effect.Packet and ScriptRows.Clauses.
use super::super::super::super::branch::decision::pattern::Pattern;
use super::*;

type Bindings = std::collections::BTreeMap<String, Id>;

impl Source<'_, '_> {
    pub(super) fn packet(&mut self, op: usize, provided: bool) -> Option<Id> {
        let mut fields = Product::new();
        self.d.effects.catalog.packet_bounds(op, |key, bound| {
            let id = if provided {
                self.g.literal(bound)
            } else {
                let id = self.g.port();
                self.g.require(id, bound);
                id
            };
            fields.insert(key, id);
        })?;
        let id = self.g.port();
        self.g.product(id, fields, provided);
        Some(id)
    }

    pub(super) fn payload_pattern(&mut self, pat: &Node, id: Id) -> Option<(Bindings, bool)> {
        let mut bound = Bindings::new();
        let total = self.payload_part(pat, id, &mut bound)?;
        Some((bound, total))
    }

    // A product only covers its payload if every component does.
    // Still check every sibling after a refutable pattern.
    fn payload_part(&mut self, pat: &Node, id: Id, bound: &mut Bindings) -> Option<bool> {
        let mut total = true;
        match single(pat).ok().map(|head| (head.kind(), head)) {
            Some((K::RecordPattern, head)) => {
                if product::tuple(self.g.products.get(&id)?) {
                    return None;
                }
                for field in head.children() {
                    if field.kind() == K::RecordPatternSpreadItem {
                        let child = one(&field, K::Pattern).ok()?;
                        total &= self.payload_part(&child, id, bound)?;
                        continue;
                    }
                    if field.kind() != K::RecordPatternField {
                        return None;
                    }
                    let key = Field::Name(identifier(&field).ok()?);
                    let item = *self.g.products.get(&id)?.get(&key)?;
                    if field.first_child().is_some() {
                        let child = one(&field, K::Pattern).ok()?;
                        total &= self.payload_part(&child, item, bound)?;
                    } else if let Field::Name(name) = key {
                        self.bind_payload(bound, name, item, &field)?;
                    }
                }
            }
            Some((K::ParenthesizedPattern, head)) if syntax::comma(&head) => {
                let fields = self.g.products.get(&id)?;
                if !product::tuple(fields) || fields.len() != head.children().count() {
                    return None;
                }
                for (i, child) in head.children().enumerate() {
                    let item = self.g.products[&id][&Field::Index(i)];
                    total &= self.payload_part(&child, item, bound)?;
                }
            }
            _ => {
                let p = Pattern::read(&self.d.lib.exports, pat).ok()?;
                total = self.constrain_pattern(&p, id);
                for name in p.binders {
                    self.bind_payload(bound, name, id, pat)?;
                }
            }
        }
        Some(total)
    }

    fn bind_payload(
        &mut self,
        bound: &mut Bindings,
        name: String,
        id: Id,
        site: &Node,
    ) -> Option<()> {
        if name != "_" && bound.insert(name.clone(), id).is_some() {
            self.schedule.invalid = Some(self.d.locate(site, error(site, Cause::Duplicate(name))));
            return None;
        }
        Some(())
    }
}
