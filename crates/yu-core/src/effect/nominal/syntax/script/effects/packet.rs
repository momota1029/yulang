//! Product fields in §5.1 and §5.7. Check each producer, then freeze
//! the selected fields in one immutable packet. The arm only reads the
//! chosen packet, even when several sites send in different field order.
use super::*;

// Resolve the leaf in the declaration's scope. The row checker and
// absent-arm emitter need the same type before there is a sender.
pub(super) struct Column {
    node: Node,
    ty: Ty,
}

pub(super) enum Payload {
    Empty,
    Single,
    Tuple(Rc<[Column]>),
    Record(Rc<[(String, Column)]>),
    From(String, Node),
}

impl Payload {
    pub(super) fn product(group: &Node, types: &declarations::Scope) -> Check<Self> {
        if group.kind() == K::NamedRecordType {
            let mut fields = group.children().collect::<Vec<_>>();
            if fields
                .pop()
                .is_none_or(|n| n.kind() != K::NamedRecordTypeClose)
                || fields.is_empty()
            {
                return Err(unsupported(group));
            }
            return Self::record(fields, K::TypeRecordField, types);
        }
        let fields = group.children().collect::<Vec<_>>();
        if fields.len() < 2 || fields.iter().any(|f| f.kind() != K::TypeExpression) {
            return Err(unsupported(group));
        }
        Self::tuple(fields, types)
    }

    pub(super) fn tuple(fields: Vec<Node>, types: &declarations::Scope) -> Check<Self> {
        let fields = fields
            .into_iter()
            .map(|node| {
                Ok(Column {
                    ty: Self::plain(&node, types)?,
                    node,
                })
            })
            .collect::<Check<Vec<_>>>()?;
        Ok(Self::Tuple(fields.into()))
    }

    pub(super) fn record(fields: Vec<Node>, kind: K, types: &declarations::Scope) -> Check<Self> {
        let mut seen = std::collections::HashSet::new();
        let mut parts = Vec::with_capacity(fields.len());
        for field in fields {
            if field.kind() != kind
                || (kind == K::TypeRecordField
                    && !tokens(&field)
                        .map(|t| t.kind())
                        .eq([K::Identifier, K::Colon]))
            {
                return Err(unsupported(&field));
            }
            let name = identifier(&field)?;
            if !seen.insert(name.clone()) {
                return Err(error(&field, Cause::Duplicate(name)));
            }
            let node = one(&field, K::TypeExpression)?;
            let ty = Self::plain(&node, types)?;
            parts.push((name, Column { node, ty }));
        }
        Ok(Self::Record(parts.into()))
    }

    pub(super) fn plain(t: &Node, types: &declarations::Scope) -> Check<Ty> {
        let mut iter = t.children().peekable();
        let arg = iter.next_if(Ty::argument);
        if iter.next().is_some() {
            return Err(unsupported(t));
        }
        let ty = Ty::read(types, t, arg)?;
        if ty == Ty::Never {
            return Err(unsupported(t));
        }
        Ok(ty)
    }
}

impl catalog::Catalog {
    pub(in super::super) fn packet_bounds(
        &self,
        id: usize,
        mut visit: impl FnMut(rows::Field, rows::Bound),
    ) -> Option<()> {
        match &self.ops[id].payload {
            Payload::Tuple(fields) => {
                for (i, field) in fields.iter().enumerate() {
                    visit(rows::Field::Index(i), field.ty.bound()?);
                }
            }
            Payload::Record(fields) => {
                for (key, field) in fields.iter() {
                    visit(rows::Field::Name(key.clone()), field.ty.bound()?);
                }
            }
            _ => return None,
        }
        Some(())
    }
}

impl Driver<'_> {
    pub(super) fn absent_packet(&mut self, id: usize, site: &Node) -> Check<Data> {
        let fresh = |d: &mut Self, field: &Column| d.fresh_port(field.ty).data(Some(field.ty));
        match &self.effects.catalog.ops[id].payload {
            Payload::Tuple(fields) => {
                let fields = fields.clone();
                Ok(Data::Tuple(
                    fields
                        .iter()
                        .map(|t| fresh(self, t))
                        .collect::<Vec<_>>()
                        .into(),
                ))
            }
            Payload::Record(fields) => {
                let fields = fields.clone();
                let values = fields
                    .iter()
                    .map(|(k, t)| (k.clone(), fresh(self, t)))
                    .collect::<Fields>();
                Ok(Data::Record(None, Rc::new(values)))
            }
            _ => Err(unsupported(site)),
        }
    }

    pub(super) fn packet(&mut self, id: usize, arg: Data, site: &Node) -> Check<Port> {
        let value = self.checked_payload(id, arg, site)?;
        if matches!(self.effects.catalog.ops[id].payload, Payload::From(..)) {
            return self.port(value, site);
        }
        // Products have no observable tag. Reuse the immutable closure
        // layout, with the producing instruction as its dispatch key.
        let Port::Closure(slot) = self.close_value(value, site)? else {
            return Err(mismatch(site));
        };
        Ok(Port::Variant(slot))
    }

    pub(super) fn packet_input(&mut self, packets: &[Option<usize>], site: &Node) -> Check<Port> {
        let inputs = packets
            .iter()
            .map(|s| s.map(Port::Variant).ok_or_else(|| unsupported(site)))
            .collect::<Check<Vec<_>>>()?;
        self.join_closures(&inputs, site)
    }

    pub(super) fn open_packet(&mut self, id: usize, packet: Data, site: &Node) -> Check<Data> {
        let names = match &self.effects.catalog.ops[id].payload {
            Payload::From(..) => return Ok(packet),
            Payload::Record(fields) => Some(fields.iter().map(|p| p.0.clone()).collect::<Vec<_>>()),
            _ => None,
        };
        let Data::Variant(slot, origin) = packet else {
            return Err(mismatch(site));
        };
        let value = self.dispatch_variant(slot, origin, site, |_, v| match &v {
            Data::Record(_, fields) => Ok(Data::Tuple(
                names
                    .as_ref()
                    .ok_or_else(|| mismatch(site))?
                    .iter()
                    .map(|k| fields[k].clone())
                    .collect(),
            )),
            _ => Ok(v),
        })?;
        if let Some(names) = names {
            let Data::Tuple(values) = value else {
                return Err(mismatch(site));
            };
            return Ok(Data::Record(
                None,
                Rc::new(names.into_iter().zip(values.iter().cloned()).collect()),
            ));
        }
        Ok(value)
    }

    pub(super) fn checked_payload(&mut self, id: usize, arg: Data, site: &Node) -> Check<Data> {
        match &self.effects.catalog.ops[id].payload {
            Payload::Tuple(types) => {
                let Data::Tuple(xs) = arg else {
                    return Err(mismatch(site));
                };
                if types.len() != xs.len() {
                    return Err(error(site, Cause::Arity));
                }
                let types = types.clone();
                let items = xs
                    .iter()
                    .zip(types.iter())
                    .map(|(x, t)| self.expect(x.clone(), &t.node, site))
                    .collect::<Check<Vec<_>>>()?;
                Ok(Data::Tuple(items.into()))
            }
            Payload::Record(types) => {
                let Data::Record(_, fields) = arg else {
                    return Err(mismatch(site));
                };
                // §4.3. The required fields determine the view in the arm.
                let mut out = Fields::new();
                let types = types.clone();
                for (name, t) in types.iter() {
                    let value = fields.get(name).ok_or_else(|| mismatch(site))?;
                    out.insert(name.clone(), self.expect(value.clone(), &t.node, site)?);
                }
                Ok(Data::Record(None, Rc::new(out)))
            }
            Payload::From(name, _) => {
                if !self.matches_type(&arg, name) {
                    return Err(mismatch(site));
                }
                Ok(arg)
            }
            _ => {
                let input = self.effects.catalog.ops[id].input;
                Ok(self.typed_port(arg, input, site)?.data(Some(input)))
            }
        }
    }
}
