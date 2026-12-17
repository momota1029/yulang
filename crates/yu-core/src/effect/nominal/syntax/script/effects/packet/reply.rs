//! ProductPackets. Pack a tuple or a record into the one-slot
//! resumption interface. Leaf slots only stage an immutable packet;
//! the resumed value never aliases staging cells.
use super::*;
use crate::recursive::branch::handlers::Closing;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(in super::super) enum ReplyProduct {
    Structural(usize),
    Nominal(usize),
}

pub(in super::super) struct ProductReply {
    recipe: Rc<[escape::Alternative]>,
    fields: Rc<Layout>,
}

enum Layout {
    Tuple(Vec<Layout>),
    Record(Option<usize>, Vec<(String, Layout)>),
    Leaf(Ty, Option<usize>),
}

impl Catalog {
    pub(in super::super) fn product_output(
        &mut self,
        id: usize,
        group: &Node,
        types: &declarations::Scope,
    ) -> Check<Ty> {
        let payload = Payload::product(group, types)?;
        // Keep the existing tuple and host signatures in their fragment.
        // Only a source declaration of a structural record reply admits records.
        payload.check_reply(group, group.kind() == K::NamedRecordType)?;
        self.replies.insert(id, payload);
        Ok(Ty::ProductReply(id))
    }

    pub(in super::super::super) fn reply_signature(&self, id: usize) -> Option<&Payload> {
        self.replies.get(&id)
    }
}

impl Payload {
    fn check_reply(&self, site: &Node, records: bool) -> Check<()> {
        match self {
            Self::Tuple(fields) => {
                for col in fields.iter() {
                    col.check_reply(records)?;
                }
            }
            Self::Record(fields) if records => {
                for (_, col) in fields.iter() {
                    col.check_reply(records)?;
                }
            }
            _ => return Err(unsupported(site)),
        }
        Ok(())
    }

    fn reply_layout(&self, d: &mut Driver<'_>, site: &Node) -> Check<(Layout, Data)> {
        match self {
            Self::Tuple(fields) => {
                let mut layout = Vec::with_capacity(fields.len());
                let mut items = Vec::with_capacity(fields.len());
                for col in fields.iter() {
                    let (field, value) = col.reply_layout(d, site)?;
                    layout.push(field);
                    items.push(value);
                }
                Ok((Layout::Tuple(layout), Data::Tuple(items.into())))
            }
            Self::Record(fields) => {
                let mut layout = Vec::with_capacity(fields.len());
                let mut items = Fields::with_capacity(fields.len());
                for (name, col) in fields.iter() {
                    let (field, value) = col.reply_layout(d, site)?;
                    layout.push((name.clone(), field));
                    items.insert(name.clone(), value);
                }
                Ok((
                    Layout::Record(None, layout),
                    Data::Record(None, Rc::new(items)),
                ))
            }
            _ => Err(unsupported(site)),
        }
    }
}

impl Column {
    fn check_reply(&self, records: bool) -> Check<()> {
        if self.optional {
            return Err(unsupported(&self.node));
        }
        match &self.ty {
            ColumnType::Leaf(Ty::Scalar(_) | Ty::Unit | Ty::List(_)) => Ok(()),
            ColumnType::Nested(p) => p.check_reply(&self.node, records),
            _ => Err(unsupported(&self.node)),
        }
    }

    fn reply_layout(&self, d: &mut Driver<'_>, site: &Node) -> Check<(Layout, Data)> {
        match &self.ty {
            ColumnType::Nested(p) => p.reply_layout(d, site),
            ColumnType::Leaf(ty) => {
                let port = d.fresh_port(*ty);
                Ok((Layout::Leaf(*ty, port.slot()), port.data(Some(*ty))))
            }
            _ => Err(unsupported(&self.node)),
        }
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
            Self::Record(Some(id), columns),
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
            Self::Tuple(fields) => {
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
            Self::Record(owner, fields) => {
                let Data::Record(actual, items) = value else {
                    return Err(mismatch(site));
                };
                match (*owner, actual.as_deref()) {
                    (None, None) => (),
                    (Some(id), Some(name))
                        if d.attached.layouts.get(name).is_some_and(|l| l.id == id) =>
                    {
                        ()
                    }
                    _ => return Err(mismatch(site)),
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
                ReplyProduct::Structural(id) => self
                    .effects
                    .catalog
                    .reply_signature(id)
                    .ok_or_else(|| unsupported(site))?
                    .clone()
                    .reply_layout(self, site)?,
                ReplyProduct::Nominal(id) => Layout::record(self, id, site)?,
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
