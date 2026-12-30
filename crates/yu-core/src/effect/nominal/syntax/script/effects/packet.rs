//! Product fields in §5.1 and §5.7. Check each producer, then freeze
//! the selected fields in one immutable packet. The arm only reads the
//! chosen packet, even when several sites send in different field order.
use super::*;
mod function;
mod http;
mod reply;
pub(in super::super) use function::{Latent, MemberType};
pub(super) use reply::{ProductReply, ReplyProduct};

// Resolve the leaf in the declaration's scope. The row checker and
// absent-arm emitter need the same type before there is a sender.
pub(in super::super) struct Column {
    node: Node,
    ty: ColumnType,
    pub(in super::super) optional: bool,
}

#[derive(Clone, Copy)]
enum ProductContext<'a, 'd> {
    Packet,
    Alias(&'a Driver<'d>),
    Declaration(&'a Driver<'d>),
    Value(&'a Driver<'d>),
    Header(&'a Driver<'d>),
}

impl<'a, 'd> ProductContext<'a, 'd> {
    fn driver(self) -> Option<&'a Driver<'d>> {
        match self {
            Self::Packet => None,
            Self::Alias(d) | Self::Declaration(d) | Self::Value(d) | Self::Header(d) => Some(d),
        }
    }
}

enum ColumnType {
    Top,
    StructuralList(Node),
    Opt(Node),
    Nominal(Node),
    Open(Option<String>, Box<[product::Collection]>),
    Headers,
    Range,
    Tags(Node),
    Array(Base),
    ListView(Ty),
    Leaf(Ty),
    Nested(Rc<Payload>),
}

impl Column {
    fn read(
        node: Node,
        optional: bool,
        types: &declarations::Scope,
        context: ProductContext<'_, '_>,
    ) -> Check<Self> {
        let ordinary = context.driver().is_some();
        // A comma-free group describes the same value shape. Keep the
        // written node for runtime checks; packet signatures remain strict.
        let inner = ordinary
            .then(|| product::transparent_type_group(&node, false))
            .flatten();
        let shape = inner.as_ref().unwrap_or(&node);
        if let Some(d) = context.driver()
            && let Some(declared) = types.aliases.plain_at(shape)
        {
            let scope = d.types_at(&declared);
            return Self::read(declared, optional, scope, context);
        }
        let ty = if context.driver().is_some_and(|d| d.denotes_top(shape)) {
            ColumnType::Top
        } else if let Some(d) = context.driver()
            && d.structural_list_annotation(shape)
        {
            // Keep the element annotation for ordinary products. A scalar
            // tag cannot describe a tuple, record or any. Packets stay closed.
            if let ProductContext::Declaration(d) = context {
                let arg = d.annotation_list_argument(shape)?;
                Self::check_argument(d, one(&arg, K::TypeExpression)?)?;
            }
            ColumnType::StructuralList(shape.clone())
        } else if matches!(
            context,
            ProductContext::Value(_) | ProductContext::Header(_)
        ) && let Some(name) = product::open_argument(shape)
            && (name.is_none() || matches!(context, ProductContext::Header(_)))
        {
            ColumnType::Open(name, Box::default())
        } else if let ProductContext::Header(d) = context
            && let Some((path, name)) = d.open_collection(shape)
        {
            ColumnType::Open(name, path.into())
        } else if let Some(d) = context.driver()
            && shape.first_child().is_some()
            && let Some(payload) = d.option_column_argument(shape)
        {
            // Even an unused alias must have a well-formed payload.
            if let ProductContext::Declaration(d) = context {
                Self::check_argument(d, payload)?;
            }
            // An option field has its own constructor and payload type,
            // independently of the enclosing key's optional presence.
            ColumnType::Opt(shape.clone())
        } else if shape.first_child().is_none() && identifier(shape).is_ok_and(|s| s == "range") {
            ColumnType::Range
        } else if ordinary
            && tokens(shape).map(|t| t.kind()).eq([K::Identifier])
            && identifier(shape).as_deref() == Ok("array")
        {
            let apply = one(shape, K::TypeApplyArgument)?;
            let element = lists::ungroup_element(one(&apply, K::TypeExpression)?)?;
            ColumnType::Array(lists::scalar_element(types, &element)?)
        } else if ordinary && let Some(tags) = symbols::annotation(shape) {
            ColumnType::Tags(tags)
        } else if let Some(d) = context.driver()
            && let Some(group) = types.aliases.record(shape, false)
        {
            ColumnType::Nested(Rc::new(Payload::alias_product(&group, d)?))
        } else if let Some(d) = context.driver()
            && (d.closed_record_owner(shape).is_some() || d.stored_item_depth(shape) == Some(0))
        {
            // An ordinary product may contain a struct or enum.
            // Keep its annotation so the graph and the emitter both
            // check the owner, including inside a list element (§4.3).
            ColumnType::Nominal(shape.clone())
        } else if tokens(shape).next().is_none()
            && let Ok(group) = single(shape)
            && (group.kind() == K::NamedRecordType
                || group.kind() == K::ParenthesizedTypeGroup && group.first_child().is_some())
        {
            ColumnType::Nested(Rc::new(Payload::product_in(&group, types, context)?))
        } else {
            let ty = Payload::plain(shape, types)?;
            if ordinary && matches!(ty, Ty::List(_)) {
                ColumnType::ListView(ty)
            } else {
                ColumnType::Leaf(ty)
            }
        };
        Ok(Self { node, ty, optional })
    }

    // Structural columns defer layout until a value arrives. Check
    // the entire annotation once at declaration time, including the
    // arity of the innermost name. Alias dependencies are acyclic.
    fn check_argument(d: &Driver<'_>, mut ty: Node) -> Check<()> {
        loop {
            ty = super::super::super::aliases::ungroup_source(ty);
            if let Some(declared) = d.types_at(&ty).aliases.plain_at(&ty) {
                ty = declared;
            } else if d.is_list_annotation(&ty) {
                ty = one(&d.annotation_list_argument(&ty)?, K::TypeExpression)?;
            } else if let Some(payload) = d.option_column_argument(&ty) {
                ty = payload;
            } else {
                let types = d.types_at(&ty);
                Self::read(ty, false, types, ProductContext::Declaration(d))?;
                return Ok(());
            }
        }
    }

    pub(in super::super) fn top(&self) -> bool {
        matches!(self.ty, ColumnType::Top)
    }

    pub(in super::super) fn structural_annotation(&self) -> Option<&Node> {
        match &self.ty {
            ColumnType::StructuralList(ty) | ColumnType::Opt(ty) | ColumnType::Nominal(ty) => {
                Some(ty)
            }
            _ => None,
        }
    }

    pub(in super::super) fn open(&self) -> Option<(Option<&str>, &[product::Collection])> {
        match &self.ty {
            ColumnType::Open(key, path) => Some((key.as_deref(), path)),
            _ => None,
        }
    }

    pub(in super::super) fn nested(&self) -> Option<&Payload> {
        match &self.ty {
            ColumnType::Nested(p) => Some(p),
            _ => None,
        }
    }

    pub(in super::super) fn headers(&self) -> bool {
        matches!(self.ty, ColumnType::Headers)
    }

    pub(in super::super) fn tags(&self) -> Option<&Node> {
        match &self.ty {
            ColumnType::Tags(tags) => Some(tags),
            _ => None,
        }
    }

    pub(in super::super) fn array_element(&self) -> Option<Base> {
        match self.ty {
            ColumnType::Array(item) => Some(item),
            _ => None,
        }
    }

    pub(in super::super) fn leaf(&self) -> Option<rows::Payload> {
        match self.ty {
            ColumnType::Leaf(ty) | ColumnType::ListView(ty) => ty.payload(),
            ColumnType::Range => Some(rows::Payload::Scalar(rows::Bound::RANGE)),
            _ => None,
        }
    }

    fn check(
        &self,
        d: &mut Driver<'_>,
        value: Data,
        site: &Node,
        caller: Option<&Env>,
    ) -> Check<Data> {
        match &self.ty {
            ColumnType::Top => Ok(value),
            ColumnType::StructuralList(ty) | ColumnType::Opt(ty) | ColumnType::Nominal(ty) => {
                d.expect(value, ty, site)
            }
            ColumnType::Open(_, path) if path.is_empty() => Ok(value),
            ColumnType::Open(_, path) => d.checked_collection(value, path, site),
            ColumnType::Tags(tags) => d.symbol_argument(value, tags, site, caller),
            ColumnType::Headers => d.http_headers(value, site).map(Data::Columns),
            ColumnType::Range => {
                let Data::Range(r) = value else {
                    return Err(mismatch(site));
                };
                Ok(d.range_packet(Rc::unwrap_or_clone(r)))
            }
            ColumnType::Leaf(ty @ (Ty::Path(_) | Ty::Handle(..) | Ty::Bytes(_))) => {
                Ok(d.typed_port(value, *ty, site)?.data(Some(*ty)))
            }
            ColumnType::ListView(_) => {
                let value = d.expect(value, &self.node, site)?;
                if !matches!(value, Data::Sequence(_) | Data::Columns(_)) {
                    return Ok(value);
                }
                // An inlined call may have no reopened source scheme.
                // Carry the written list view on a separate register;
                // the caller can still use its original array directly.
                let view = d.snapshot(&value, site)?;
                d.arrays.retain_list_view(&view);
                Ok(view)
            }
            ColumnType::Array(_) | ColumnType::Leaf(_) => d.expect(value, &self.node, site),
            ColumnType::Nested(p) => p.view(d, value, site, caller),
        }
    }

    // An ordinary record can omit a key; the join will add a presence
    // bit if another producer supplies it. Open fields and closed
    // tag sets have no canonical padding value.
    fn lacks_padding(&self) -> bool {
        match &self.ty {
            ColumnType::Top
            | ColumnType::Tags(_)
            | ColumnType::Open(..)
            | ColumnType::Nominal(_) => true,
            ColumnType::Nested(p) => match p.as_ref() {
                Payload::Tuple(fields) => fields.iter().any(Column::lacks_padding),
                Payload::Record(fields) => fields.iter().any(|(_, t)| t.lacks_padding()),
                _ => false,
            },
            _ => false,
        }
    }

    fn filler(&self, d: &mut Driver<'_>, absent_arm: bool) -> Check<Data> {
        match &self.ty {
            ColumnType::Headers => Ok(d.empty_columns(Driver::header_shape())),
            ColumnType::Range => Ok(d.range_template()),
            ColumnType::Nested(p) => p.filler(d, absent_arm, &self.node),
            ColumnType::Opt(_) => {
                let [_, nil] = d.lib.option_tags().ok_or_else(|| unsupported(&self.node))?;
                Ok(Data::Symbol(Tag::Enum(nil), None))
            }
            ColumnType::Array(_) | ColumnType::StructuralList(_) => {
                // The missing field has an inert, correctly typed payload.
                let empty = Data::Sequence(d.pack(Vec::new(), &self.node)?);
                d.expect(empty, &self.node, &self.node)
            }
            ColumnType::Leaf(ty) if absent_arm => Ok(d.fresh_port(*ty).data(Some(*ty))),
            ColumnType::Leaf(Ty::Scalar(b)) => Ok(Data::literal(Driver::filler(*b))),
            ColumnType::ListView(_) | ColumnType::Leaf(Ty::List(_)) => {
                Ok(Data::Sequence(d.pack(Vec::new(), &self.node)?))
            }
            ColumnType::Leaf(Ty::Unit) => Ok(Data::unit()),
            _ => Err(unsupported(&self.node)),
        }
    }
}

#[derive(Clone)]
pub(in super::super) enum Payload {
    Empty,
    Single,
    Member(Rc<MemberType>),
    Tuple(Rc<[Column]>),
    Record(Rc<[(String, Column)]>),
    From(String, Node),
}

impl Payload {
    pub(super) fn respond(group: &Node, attached: &attached::Catalog) -> Check<Self> {
        let [slot, bytes] = children(group, [K::TypeExpression, K::TypeExpression])?;
        if group.kind() != K::ParenthesizedTypeGroup
            || slot.first_child().is_some()
            || bytes.first_child().is_some()
            || identifier(&slot)? != "respond_slot"
            || identifier(&bytes)? != "bytes"
        {
            return Err(unsupported(group));
        }
        let slot_ty = net::handle_ty(attached, net::SLOT, group)?;
        let bytes_ty = Ty::Bytes(
            attached
                .layouts
                .get(text::BYTES)
                .ok_or_else(|| unsupported(group))?
                .id,
        );
        Ok(Self::Tuple(
            [(slot, slot_ty), (bytes, bytes_ty)]
                .map(|(node, ty)| Column {
                    node,
                    ty: ColumnType::Leaf(ty),
                    optional: false,
                })
                .into(),
        ))
    }

    pub(super) fn flat_tuple(&self, types: &[Ty]) -> bool {
        matches!(self, Self::Tuple(cols) if cols.len() == types.len()
            && cols.iter().zip(types).all(|(col,ty)| matches!(col.ty, ColumnType::Leaf(t) if t == *ty)))
    }

    pub(super) fn row_pair(&self, second: Ty) -> bool {
        self.flat_tuple(&[Ty::Scalar(Base::Int), second])
    }

    pub(super) fn path_chunk(&self, path: Ty) -> bool {
        matches!(self, Self::Tuple(cols) if matches!(cols.as_ref(), [p, start, size]
            if matches!(p.ty, ColumnType::Leaf(t) if t == path)
            && matches!(start.ty, ColumnType::Leaf(Ty::Scalar(Base::Int)))
            && matches!(size.ty, ColumnType::Leaf(Ty::Scalar(Base::Int)))))
    }

    pub(super) fn path_range(&self, path: Ty, write: bool) -> bool {
        let Self::Tuple(cols) = self else {
            return false;
        };
        let [a, b, parts @ ..] = cols.as_ref() else {
            return false;
        };
        matches!(a.ty,ColumnType::Leaf(t) if t==path)
            && matches!(b.ty, ColumnType::Range)
            && if write {
                matches!(parts,[t] if matches!(t.ty,ColumnType::Leaf(Ty::Scalar(Base::Str))))
            } else {
                parts.is_empty()
            }
    }

    pub(super) fn path_text(&self, path: Ty) -> bool {
        matches!(self, Self::Tuple(cols) if matches!(cols.as_ref(),[a,b] if matches!(a.ty,ColumnType::Leaf(t) if t==path) && matches!(b.ty,ColumnType::Leaf(Ty::Scalar(Base::Str)))))
    }

    // §3b.3. Here the declaration has already fixed the field's presence.
    pub(super) fn check_defaults(&self, pattern: &Node) -> Check<()> {
        use super::super::super::branch::decision::pattern::alternatives;
        if !matches!(self, Self::Tuple(_) | Self::Record(_)) {
            return Ok(());
        }
        for (head, _) in alternatives(pattern)? {
            match (self, head.kind()) {
                (Self::Tuple(fields), K::ParenthesizedPattern) => {
                    for (child, col) in head.children().zip(fields.iter()) {
                        if let Some(p) = col.nested() {
                            p.check_defaults(&child)?;
                        }
                    }
                }
                (Self::Record(fields), K::RecordPattern) => {
                    for field in head.children() {
                        if field.kind() == K::RecordPatternSpreadItem {
                            self.check_defaults(&one(&field, K::Pattern)?)?;
                            continue;
                        }
                        let key = identifier(&field)?;
                        let Some((_, col)) = fields.iter().find(|(name, _)| name == &key) else {
                            continue;
                        };
                        if !col.optional
                            && field
                                .last_child()
                                .is_some_and(|n| n.kind() == K::OperatorChain)
                        {
                            return Err(mismatch(&field));
                        }
                        if let Some(p) = col.nested()
                            && let Some(child) =
                                field.first_child().filter(|n| n.kind() == K::Pattern)
                        {
                            p.check_defaults(&child)?;
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    pub(super) fn product(group: &Node, types: &declarations::Scope) -> Check<Self> {
        Self::product_in(group, types, ProductContext::Packet)
    }

    pub(in super::super) fn check_alias(group: &Node, d: &Driver<'_>) -> Check<()> {
        if group.kind() == K::TypeExpression {
            return Column::check_argument(d, group.clone());
        }
        Self::product_in(group, d.types_at(group), ProductContext::Declaration(d))?;
        Ok(())
    }

    pub(in super::super) fn alias_product(group: &Node, d: &Driver<'_>) -> Check<Self> {
        Self::product_in(group, d.types_at(group), ProductContext::Alias(d))
    }

    pub(in super::super) fn annotated_product(
        group: &Node,
        d: &Driver<'_>,
        header: bool,
    ) -> Check<Self> {
        let context = if header {
            ProductContext::Header(d)
        } else {
            ProductContext::Value(d)
        };
        Self::product_in(group, d.types_at(group), context)
    }

    // Ordinary structurally typed values can have a zero-field record
    // view. An effect packet still uses the existing nonempty layout.
    fn product_in(
        group: &Node,
        types: &declarations::Scope,
        context: ProductContext<'_, '_>,
    ) -> Check<Self> {
        if group.kind() == K::NamedRecordType {
            let mut fields = group.children().collect::<Vec<_>>();
            if fields
                .pop()
                .is_none_or(|n| n.kind() != K::NamedRecordTypeClose)
                || fields.is_empty() && matches!(context, ProductContext::Packet)
            {
                return Err(unsupported(group));
            }
            return Self::record_in(fields, K::TypeRecordField, types, context);
        }
        let fields = group.children().collect::<Vec<_>>();
        // Only an ordinary annotation admits a written singleton tuple.
        // The index-zero field remains a product, not its scalar member.
        let singleton = !matches!(context, ProductContext::Packet)
            && group.kind() == K::ParenthesizedTypeGroup
            && fields.len() == 1
            && product::comma(group);
        if (fields.len() < 2 && !singleton) || fields.iter().any(|f| f.kind() != K::TypeExpression)
        {
            return Err(unsupported(group));
        }
        Self::tuple_in(fields, types, context)
    }

    pub(super) fn tuple(fields: Vec<Node>, types: &declarations::Scope) -> Check<Self> {
        Self::tuple_in(fields, types, ProductContext::Packet)
    }

    fn tuple_in(
        fields: Vec<Node>,
        types: &declarations::Scope,
        context: ProductContext<'_, '_>,
    ) -> Check<Self> {
        let fields = fields
            .into_iter()
            .map(|node| Column::read(node, false, types, context))
            .collect::<Check<Vec<_>>>()?;
        Ok(Self::Tuple(fields.into()))
    }

    pub(super) fn record(fields: Vec<Node>, kind: K, types: &declarations::Scope) -> Check<Self> {
        Self::record_in(fields, kind, types, ProductContext::Packet)
    }

    fn record_in(
        fields: Vec<Node>,
        kind: K,
        types: &declarations::Scope,
        context: ProductContext<'_, '_>,
    ) -> Check<Self> {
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
            let (name, optional) = product::field_name(&field)?;
            if !seen.insert(name.clone()) {
                return Err(error(&field, Cause::Duplicate(name)));
            }
            let node = one(&field, K::TypeExpression)?;
            parts.push((name, Column::read(node, optional, types, context)?));
        }
        Ok(Self::Record(parts.into()))
    }

    pub(super) fn plain(t: &Node, types: &declarations::Scope) -> Check<Ty> {
        let mut iter = super::super::super::aliases::after_path(t).peekable();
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

impl Payload {
    fn filler(&self, d: &mut Driver<'_>, absent_arm: bool, site: &Node) -> Check<Data> {
        match self {
            Self::Tuple(fields) => {
                let values = fields
                    .iter()
                    .map(|t| t.filler(d, absent_arm))
                    .collect::<Check<Vec<_>>>()?;
                Ok(Data::Tuple(values.into()))
            }
            Self::Record(fields) => {
                let mut values = Fields::with_capacity(fields.len());
                for (k, t) in fields.iter() {
                    let mut v = t.filler(d, absent_arm)?;
                    if t.optional {
                        v = Data::optional(Data::literal(Value::Bit(false)), v);
                    }
                    values.insert(k.clone(), v);
                }
                Ok(Data::Record(None, Rc::new(values)))
            }
            _ => Err(unsupported(site)),
        }
    }

    pub(in super::super) fn view(
        &self,
        d: &mut Driver<'_>,
        arg: Data,
        site: &Node,
        caller: Option<&Env>,
    ) -> Check<Data> {
        match self {
            Self::Member(ty) => {
                if matches!(ty.as_ref(), MemberType::Arrow(..)) && !arg.callable() {
                    return Err(mismatch(site));
                }
                Ok(arg)
            }
            Self::Tuple(types) => {
                let Data::Tuple(xs) = arg else {
                    return Err(mismatch(site));
                };
                if types.len() != xs.len() {
                    return Err(error(site, Cause::Arity));
                }
                let items = xs
                    .iter()
                    .zip(types.iter())
                    .map(|(x, t)| t.check(d, x.clone(), site, caller))
                    .collect::<Check<Vec<_>>>()?;
                Ok(Data::Tuple(items.into()))
            }
            Self::Record(types) => d.record_view(arg, types, site, caller),
            _ => Err(unsupported(site)),
        }
    }
}

impl catalog::Catalog {
    pub(in super::super) fn signature(&self, id: usize) -> &Payload {
        &self.ops[id].payload
    }
}

impl Driver<'_> {
    pub(super) fn absent_packet(&mut self, id: usize, site: &Node) -> Check<Data> {
        self.effects
            .catalog
            .signature(id)
            .clone()
            .filler(self, true, site)
    }

    pub(super) fn packet(&mut self, id: usize, arg: Data, site: &Node) -> Check<Port> {
        let mut value = self.checked_payload(id, arg, site)?;
        let terminal = self.effects.catalog.terminal(id);
        if let Some(
            HostOp::Rows(RowOp::Push | RowOp::Get) | HostOp::Hdf5(..) | HostOp::System(..),
        ) = terminal
        {
            // Freeze literals and lists in declaration order. Path values
            // already have a byte-list slot from Column::check.
            let Data::Tuple(items) = &mut value else {
                return Err(mismatch(site));
            };
            let Payload::Tuple(cols) = self.effects.catalog.signature(id).clone() else {
                return Err(mismatch(site));
            };
            for (item, col) in Rc::make_mut(items).iter_mut().zip(cols.iter()) {
                if col.headers() {
                    // Column::check already pinned every header slot.
                    continue;
                }
                let ColumnType::Leaf(ty) = col.ty else {
                    return Err(unsupported(site));
                };
                if !matches!(ty, Ty::Path(_) | Ty::Bytes(_)) {
                    *item = self.typed_port(item.clone(), ty, site)?.data(Some(ty));
                }
            }
        } else if matches!(terminal, Some(HostOp::File(FileOp::ReadChunk, _))) {
            let Data::Tuple(items) = &mut value else {
                return Err(mismatch(site));
            };
            let [_, start, size] = Rc::make_mut(items) else {
                return Err(mismatch(site));
            };
            let int = Ty::Scalar(Base::Int);
            for item in [start, size] {
                *item = self.typed_port(item.clone(), int, site)?.data(Some(int));
            }
        } else if matches!(
            terminal,
            Some(HostOp::File(
                FileOp::Store | FileOp::AmbientSet | FileOp::WriteAt,
                ..
            ))
        ) {
            // Force even a literal into a slot. The host sees the same
            // immutable packet as a user handler.
            let Data::Tuple(items) = &mut value else {
                return Err(mismatch(site));
            };
            let [.., text] = Rc::make_mut(items) else {
                return Err(mismatch(site));
            };
            let ty = Ty::Scalar(Base::Str);
            *text = self.typed_port(text.clone(), ty, site)?.data(Some(ty));
        }
        if matches!(self.effects.catalog.ops[id].payload, Payload::From(..)) {
            return self.port(value, site);
        }
        if terminal.is_some() && matches!(&value, Data::Tuple(_)) {
            return self.close_host_packet(value, site);
        }
        // Products have no observable tag. Reuse the immutable closure
        // layout, with the producing instruction as its dispatch key.
        let Port::Closure(slot) = self.close_value(value, site)? else {
            return Err(mismatch(site));
        };
        Ok(Port::Variant(slot))
    }

    pub(super) fn packet_input(
        &mut self,
        packets: &[Option<PacketPort>],
        site: &Node,
    ) -> Check<Port> {
        let inputs = packets
            .iter()
            .map(|p| {
                Ok(match p.ok_or_else(|| unsupported(site))? {
                    PacketPort::Unit => Port::Unit,
                    PacketPort::Variant(i) => Port::Variant(i),
                    PacketPort::Product(i) => Port::Product(i),
                    PacketPort::Closure(i) => Port::Closure(i),
                })
            })
            .collect::<Check<Vec<_>>>()?;
        self.join_arms(&inputs, site)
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
            p @ (Payload::Tuple(_) | Payload::Record(_) | Payload::Member(_)) => {
                p.clone().view(self, arg, site, None)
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

    pub(in super::super) fn annotated_record(
        &mut self,
        arg: Data,
        group: &Node,
        site: &Node,
        header: bool,
    ) -> Check<Data> {
        let Payload::Record(fields) = Payload::annotated_product(group, self, header)? else {
            return Err(unsupported(group));
        };
        self.record_view(arg, &fields, site, None)
    }

    // Give each producer the same declared shape. The bit and its
    // payload travel together through packing, forwarding and resume.
    fn record_view(
        &mut self,
        arg: Data,
        types: &[(String, Column)],
        site: &Node,
        caller: Option<&Env>,
    ) -> Check<Data> {
        let Data::Record(None, fields) = arg else {
            return Err(mismatch(site));
        };
        let mut out = Fields::with_capacity(types.len());
        for (name, t) in types {
            let value = match fields.get(name) {
                Some(Data::Optional(pair)) if t.optional => {
                    // The check still contributes constraints, but any
                    // runtime conversion needs a live source register.
                    let gate = self.unless(pair.0.clone(), site)?;
                    let value = t.check(self, pair.1.clone(), site, caller)?;
                    self.patch(gate);
                    Data::optional(pair.0.clone(), value)
                }
                Some(Data::Optional(_)) => return Err(mismatch(site)),
                Some(value) => {
                    let v = t.check(self, value.clone(), site, caller)?;
                    if t.optional {
                        Data::optional(Data::literal(Value::Bit(true)), v)
                    } else {
                        v
                    }
                }
                None if t.optional && t.lacks_padding() => continue,
                None if t.optional => {
                    let pad = t.filler(self, false)?;
                    Data::optional(Data::literal(Value::Bit(false)), pad)
                }
                None => return Err(mismatch(site)),
            };
            out.insert(name.clone(), value);
        }
        Ok(Data::Record(None, Rc::new(out)))
    }
}
