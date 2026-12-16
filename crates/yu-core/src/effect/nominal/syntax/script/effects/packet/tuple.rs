//! ProductPackets. A tuple reply has one recipe per operation, separate
//! from the request. Construct the recipe on first use in this driver.
//! Its leaf slots are private staging cells, never the resumed value.
use super::*;
use crate::recursive::branch::handlers::Closing;

pub(in super::super) struct Tuple {
    recipe: Rc<[escape::Alternative]>,
    fields: Rc<Layout>,
}

enum Layout {
    Product(Vec<Layout>),
    Leaf(Ty, Option<usize>),
}

impl Catalog {
    pub(in super::super) fn tuple_output(
        &mut self,
        id: usize,
        group: &Node,
        types: &declarations::Scope,
    ) -> Check<Ty> {
        let payload = Payload::product(group, types)?;
        payload.check_reply(group)?;
        self.replies.insert(id, payload);
        Ok(Ty::Tuple(id))
    }

    pub(in super::super::super) fn reply_signature(&self, id: usize) -> Option<&Payload> {
        self.replies.get(&id)
    }
}

impl Payload {
    fn check_reply(&self, site: &Node) -> Check<()> {
        let Self::Tuple(fields) = self else {
            return Err(unsupported(site));
        };
        for col in fields.iter() {
            match &col.ty {
                ColumnType::Leaf(Ty::Scalar(_) | Ty::Unit | Ty::List(_)) => (),
                ColumnType::Nested(p) => p.check_reply(&col.node)?,
                _ => return Err(unsupported(&col.node)),
            }
        }
        Ok(())
    }

    fn reply_layout(&self, d: &mut Driver<'_>, site: &Node) -> Check<(Layout, Data)> {
        let Self::Tuple(fields) = self else {
            return Err(unsupported(site));
        };
        let mut layout = Vec::with_capacity(fields.len());
        let mut items = Vec::with_capacity(fields.len());
        for col in fields.iter() {
            let (field, value) = match &col.ty {
                ColumnType::Nested(p) => p.reply_layout(d, site)?,
                ColumnType::Leaf(ty) => {
                    let port = d.fresh_port(*ty);
                    (Layout::Leaf(*ty, port.slot()), port.data(Some(*ty)))
                }
                _ => return Err(unsupported(&col.node)),
            };
            layout.push(field);
            items.push(value);
        }
        Ok((Layout::Product(layout), Data::Tuple(items.into())))
    }
}

impl Layout {
    fn sources(
        &self,
        d: &mut Driver<'_>,
        value: Data,
        site: &Node,
        moves: &mut Vec<Step>,
    ) -> Check<()> {
        match self {
            Self::Product(fields) => {
                let Data::Tuple(items) = value else {
                    return Err(mismatch(site));
                };
                if fields.len() != items.len() {
                    return Err(mismatch(site));
                }
                for (field, item) in fields.iter().zip(items.iter()) {
                    field.sources(d, item.clone(), site, moves)?;
                }
            }
            Self::Leaf(ty, dest) => {
                let port = d.typed_port(value, *ty, site)?;
                if let Some(to) = *dest {
                    moves.push(Step::Set {
                        to,
                        from: port.slot().ok_or_else(|| mismatch(site))?,
                    });
                }
            }
        }
        Ok(())
    }
}

impl Driver<'_> {
    pub(in super::super) fn tuple_reply(&mut self, id: usize, site: &Node) -> Check<Port> {
        if !self.effects.tuples.contains_key(&id) {
            let payload = self
                .effects
                .catalog
                .reply_signature(id)
                .ok_or_else(|| unsupported(site))?
                .clone();
            let (fields, template) = payload.reply_layout(self, site)?;
            let recipe = Rc::from([self.recipe(template, site)?]);
            self.effects.tuples.insert(
                id,
                Tuple {
                    recipe,
                    fields: Rc::new(fields),
                },
            );
        }
        let slot = self.opaque(Kind::Closure);
        self.effects
            .closures
            .insert(slot, self.effects.tuples[&id].recipe.clone());
        Ok(Port::Product(slot))
    }

    pub(in super::super) fn tuple_answer(
        &mut self,
        id: usize,
        v: Data,
        site: &Node,
    ) -> Check<Port> {
        let port = self.tuple_reply(id, site)?;
        let layout = &self.effects.tuples[&id];
        let tag = layout.recipe[0].tag;
        let fields = layout.fields.clone();
        let mut moves = Vec::new();
        fields.sources(self, v, site, &mut moves)?;
        self.steps.extend(moves);
        self.emit_control(Control::Closing(Closing::Make {
            tag,
            to: port.slot().unwrap(),
        }));
        Ok(port)
    }
}
