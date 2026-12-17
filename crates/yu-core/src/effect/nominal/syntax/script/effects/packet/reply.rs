//! ProductPackets. Pack a tuple or a named record into the one-slot
//! resumption interface. Leaf slots only stage an immutable packet;
//! the resumed value never aliases staging cells.
use super::*;
use crate::recursive::branch::handlers::Closing;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(in super::super) enum ReplyProduct {
    Tuple(usize),
    Record(usize),
}

pub(in super::super) struct ProductReply {
    recipe: Rc<[escape::Alternative]>,
    fields: Rc<Layout>,
}

enum Layout {
    Product(Vec<Layout>),
    Record(usize, Vec<(String, Layout)>),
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
    fn record(d: &mut Driver<'_>, id: usize, site: &Node) -> Check<(Self, Data)> {
        let (owner, layout) = d.attached.layout_by_id(id).ok_or_else(|| mismatch(site))?;
        let owner = owner.to_string();
        let layout = layout.clone();
        let fields = layout.fields.as_ref().ok_or_else(|| mismatch(site))?;
        let mut columns = Vec::with_capacity(fields.len());
        let mut record = Fields::new();
        for (name, kind) in fields {
            let attached::Column::Fixed(base) = kind else {
                return Err(mismatch(site));
            };
            let ty = Ty::Scalar(*base);
            let port = d.fresh_port(ty);
            columns.push((name.clone(), Self::Leaf(ty, port.slot())));
            record.insert(name.clone(), port.data(Some(ty)));
        }
        Ok((
            Self::Record(id, columns),
            Data::Record(Some(owner), Rc::new(record)),
        ))
    }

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
            Self::Record(id, fields) => {
                let Data::Record(Some(actual), items) = value else {
                    return Err(mismatch(site));
                };
                if !d
                    .attached
                    .layouts
                    .get(&actual)
                    .is_some_and(|layout| layout.id == *id)
                {
                    return Err(mismatch(site));
                }
                for (name, field) in fields {
                    let item = items.get(name).ok_or_else(|| mismatch(site))?;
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
    pub(in super::super) fn product_reply(
        &mut self,
        product: ReplyProduct,
        site: &Node,
    ) -> Check<Port> {
        if !self.effects.products.contains_key(&product) {
            let (fields, template) = match product {
                ReplyProduct::Tuple(id) => self
                    .effects
                    .catalog
                    .reply_signature(id)
                    .ok_or_else(|| unsupported(site))?
                    .clone()
                    .reply_layout(self, site)?,
                ReplyProduct::Record(id) => Layout::record(self, id, site)?,
            };
            let recipe = Rc::from([self.recipe(template, site)?]);
            self.effects.products.insert(
                product,
                ProductReply {
                    recipe,
                    fields: Rc::new(fields),
                },
            );
        }
        let slot = self.opaque(Kind::Closure);
        self.effects
            .closures
            .insert(slot, self.effects.products[&product].recipe.clone());
        Ok(Port::Product(slot))
    }

    pub(in super::super) fn product_answer(
        &mut self,
        product: ReplyProduct,
        v: Data,
        site: &Node,
    ) -> Check<Port> {
        let port = self.product_reply(product, site)?;
        let layout = &self.effects.products[&product];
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
