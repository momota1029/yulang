//! The HTTP packet carries a real list (str, bytes). Keep its three
//! checked columns even for a literal [] and for a handler with no sender.
use super::*;
use crate::effect::nominal::syntax::aliases::written_name;

impl Payload {
    pub(in super::super) fn http(group: &Node, attached: &attached::Catalog) -> Check<Self> {
        let [post, url, headers, body, timeout, body_limit, header_limit] =
            children(group, [K::TypeExpression; 7])?;
        let item = one(&one(&headers, K::TypeApplyArgument)?, K::TypeExpression)?;
        let pair = one(&item, K::ParenthesizedTypeGroup)?;
        let [name, value] = children(&pair, [K::TypeExpression; 2])?;
        if group.kind() != K::ParenthesizedTypeGroup
            || identifier(&headers)? != "list"
            || [
                (&post, "bool"),
                (&url, "str"),
                (&name, "str"),
                (&value, text::BYTES),
                (&body, text::BYTES),
                (&timeout, "int"),
                (&body_limit, "int"),
                (&header_limit, "int"),
            ]
            .into_iter()
            .any(|(node, spelling)| written_name(node).as_deref() != Some(spelling))
        {
            return Err(unsupported(group));
        }
        let bytes = Ty::Bytes(
            attached
                .layouts
                .get(text::BYTES)
                .ok_or_else(|| unsupported(group))?
                .id,
        );
        let int = Ty::Scalar(Base::Int);
        let leaf = |node, ty| Column {
            node,
            ty: ColumnType::Leaf(ty),
            optional: false,
        };
        Ok(Self::Tuple(
            [
                leaf(post, Ty::Scalar(Base::Bool)),
                leaf(url, Ty::Scalar(Base::Str)),
                Column {
                    node: headers,
                    ty: ColumnType::Headers,
                    optional: false,
                },
                leaf(body, bytes),
                leaf(timeout, int),
                leaf(body_limit, int),
                leaf(header_limit, int),
            ]
            .into(),
        ))
    }
}

impl Driver<'_> {
    pub(in super::super) fn header_shape() -> lists::RowShape {
        use lists::RowShape;
        RowShape::Tuple([RowShape::Leaf, RowShape::Bytes].into())
    }

    pub(in super::super) fn http_headers(
        &mut self,
        mut value: Data,
        site: &Node,
    ) -> Check<lists::Columns> {
        let shape = Self::header_shape();
        if matches!(value, Data::Sequence(i) if self.general_empty(i)) {
            value = self.empty_columns(shape.clone());
        }
        let Data::Columns(mut fields) = value else {
            return Err(mismatch(site));
        };
        if fields.shape != shape || fields.len() != shape.width() {
            return Err(mismatch(site));
        }
        for (slot, base) in
            Rc::make_mut(&mut fields.slots)
                .iter_mut()
                .zip([Base::Str, Base::Int, Base::Int])
        {
            *slot = self.pin_list(*slot, base, site)?;
        }
        Ok(fields)
    }
}
