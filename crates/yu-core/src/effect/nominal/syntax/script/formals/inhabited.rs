//! §3.4, §3b.5. Recover an inhabited written product when a syntactic
//! scan defers on an alias or a nested never. Do not infer an input type.
use super::*;

#[derive(Clone, Copy)]
enum Evidence {
    Value,
    ValueType,
}

impl Evidence {
    fn field(self, optional: bool) -> Self {
        if optional { Self::ValueType } else { self }
    }
}

impl Driver<'_> {
    // Use the source of a resolved record alias, including the scopes of
    // its fields. A spread or repeated label does not
    // provide the closed required-domain witness needed by this check.
    fn written_fields(&self, ty: &Node) -> Option<HashMap<String, (bool, Node)>> {
        let ty = super::super::super::aliases::ungroup_source(ty.clone());
        let record = self.types_at(&ty).aliases.record(&ty, false).or_else(|| {
            has_tokens(&ty, [])
                .then(|| one(&ty, K::NamedRecordType).ok())
                .flatten()
        })?;
        let mut fields = HashMap::new();
        for field in record.children() {
            // The closing delimiter is a CST node, not a field.
            if field.kind() == K::NamedRecordTypeClose {
                break;
            }
            if field.kind() != K::TypeRecordField {
                return None;
            }
            let (name, optional) = product::field_name(&field).ok()?;
            if fields
                .insert(name, (optional, one(&field, K::TypeExpression).ok()?))
                .is_some()
            {
                return None;
            }
        }
        Some(fields)
    }

    fn written_tuple_types(&self, ty: &Node) -> Option<Vec<Node>> {
        let ty = super::super::super::aliases::ungroup_source(ty.clone());
        if tokens(&ty).next().is_some() {
            return None;
        }
        let group = one(&ty, K::ParenthesizedTypeGroup).ok()?;
        if !product::comma(&group) {
            return None;
        }
        let types: Vec<_> = group.children().collect();
        types
            .iter()
            .all(|ty| ty.kind() == K::TypeExpression)
            .then_some(types)
    }

    // A bare builtin never denotes no value. A shadow or application
    // must not acquire that meaning merely from its spelling.
    fn written_never(&self, ty: &Node) -> bool {
        let ty = super::super::super::aliases::ungroup_source(ty.clone());
        plain_identifier(&ty) == Some("never")
            && ty.first_child().is_none()
            && !self.types_at(&ty).declared_type("never")
            && !self.types_at(&ty).aliases.contains_at(&ty, "never")
            && self.declared_structure(&ty).is_none()
    }

    // A standard list or array can be empty at any value type (§4b.1,
    // §6.5). Recognize only the complete resolved unary application;
    // do not transfer a value from a different element type.
    fn written_sequence_item(&self, ty: &Node) -> Option<Node> {
        if !kinds::standard_list_head(self, ty)
            || super::super::super::aliases::has_path(ty)
                && !self.standard_type_path(ty, ["data", "list", "list"], true)
            || !ty
                .children()
                .all(|n| matches!(n.kind(), K::TypePathTail | K::TypeApplyArgument))
        {
            return None;
        }
        one(&self.annotation_list_argument(ty).ok()?, K::TypeExpression).ok()
    }

    fn written_scalar_witness(&self, ty: &Node) -> bool {
        // A scalar-looking prefix is not a resolved qualified name,
        // whether this component supplies a value or the failed test.
        (!super::super::super::aliases::has_path(ty)
            || self.types_at(ty).aliases.linked_scalar_at(ty).is_some())
            && self.written_formal_domain(ty.clone()).is_some()
    }

    // A product value needs values of its required components, whereas
    // forming a product type only requires their types. Thus (never,int)
    // has no value, but it is a valid item type for an empty list.
    fn written_evidence(&self, ty: Node, need: Evidence, remaining: &mut usize) -> Option<()> {
        let mut pending = vec![(ty, need)];
        while let Some((ty, need)) = pending.pop() {
            *remaining = remaining.checked_sub(1)?;
            let ty = super::super::super::aliases::ungroup_source(ty);
            if self.written_scalar_witness(&ty)
                || matches!(need, Evidence::ValueType) && self.written_never(&ty)
            {
                continue;
            }
            if let Some(item) = self.written_sequence_item(&ty) {
                pending.push((item, Evidence::ValueType));
            } else if let Some(types) = self.written_tuple_types(&ty) {
                pending.extend(types.into_iter().map(|field| (field, need)));
            } else if let Some(fields) = self.written_fields(&ty) {
                pending.extend(
                    fields
                        .into_values()
                        .map(|(optional, field)| (field, need.field(optional))),
                );
            } else {
                return None;
            }
        }
        Some(())
    }

    // A product is inhabited only when every component is. Establish
    // that evidence from its written domain (or complete positional
    // component annotations), without guessing an inferred sibling.
    // Skip alternatives, open records, nominal domains and
    // overlapping annotations: their evidence belongs to ordinary typing.
    pub(super) fn inhabited_product_refutation(&self, formal: &Node) -> Option<Node> {
        let shape = bindings::BindingShape::read_parameter(formal).ok()?;
        if !(shape.head.kind() == K::RecordPattern
            || shape.head.kind() == K::ParenthesizedPattern && product::comma(&shape.head))
        {
            return None;
        }
        let mut pending = vec![(shape, None)];
        let mut refutation = None;
        // Alias resolution already rejects recursive structural aliases
        // and limits an expanded record to 16,384 nodes. Also bound
        // the total of these witnesses, including repeated aliases in a
        // single formal; exceeding the budget defers to ordinary typing.
        let mut remaining = 16_384usize;
        while let Some((shape, inherited)) = pending.pop() {
            remaining = remaining.checked_sub(1)?;
            if shape.annotation.is_some() && inherited.is_some() {
                return None;
            }
            let ty = shape.annotation.or(inherited);
            let head = shape.head;
            if head.kind() == K::ParenthesizedPattern && product::comma(&head) {
                let fields: Vec<_> = head.children().collect();
                if fields.is_empty() || fields.iter().any(|p| p.kind() != K::Pattern) {
                    return None;
                }
                let types = match ty {
                    Some(ty) => {
                        let types = self.written_tuple_types(&ty)?;
                        if types.len() != fields.len() {
                            return None;
                        }
                        types.into_iter().map(Some).collect()
                    }
                    None => vec![None; fields.len()],
                };
                // Keep source order for the refutable leaf.
                for (field, ty) in fields.into_iter().zip(types).rev() {
                    pending.push((bindings::BindingShape::read_parameter(&field).ok()?, ty));
                }
            } else if head.kind() == K::RecordPattern {
                let mut declared = self.written_fields(&ty?)?;
                let mut children = Vec::new();
                for field in head.children() {
                    if field.kind() != K::RecordPatternField {
                        return None;
                    }
                    let (optional, ty) = declared.remove(&identifier(&field).ok()?)?;
                    if optional {
                        // Presence, defaults and optional-field selection
                        // are outside this witness.
                        return None;
                    }
                    match (field.first_child(), field.children().count()) {
                        (None, 0) => self.written_evidence(ty, Evidence::Value, &mut remaining)?,
                        (Some(pat), 1) if pat.kind() == K::Pattern => children
                            .push((bindings::BindingShape::read_parameter(&pat).ok()?, Some(ty))),
                        // Defaults and spreads have their own matching rules.
                        _ => return None,
                    }
                }
                // An omitted required sibling might have an empty type.
                for (optional, ty) in declared.into_values() {
                    self.written_evidence(ty, Evidence::Value.field(optional), &mut remaining)?;
                }
                pending.extend(children.into_iter().rev());
            } else {
                let ty = ty?;
                if !self.written_scalar_witness(&ty) {
                    // This component need not supply the failing test,
                    // but it must be possible to construct a value in it.
                    if head.kind() != K::IdentifierPattern {
                        return None;
                    }
                    self.written_evidence(ty, Evidence::Value, &mut remaining)?;
                    continue;
                }
                if !matches!(
                    head.kind(),
                    K::IntegerPattern
                        | K::RangePattern
                        | K::StringLiteral
                        | K::IdentifierPattern
                        | K::ParenthesizedPattern
                ) {
                    return None;
                }
                if head.kind() == K::ParenthesizedPattern && head.first_child().is_some() {
                    return None;
                }
                // A pattern resolves where it is written, not at the
                // field declaration supplied by a different module.
                let constructor = head.kind() == K::IdentifierPattern
                    && plain_identifier(&head)
                        .is_some_and(|name| !matches!(name, "true" | "false"))
                    && {
                        let scope = self.types_at(&head);
                        matches!(scope.resolve(&head, None), Ok(Some(key)) if !scope.unary(key))
                    };
                if refutation.is_none() && (self.literal_test(&head) || constructor) {
                    refutation = Some(head);
                }
            }
        }
        refutation
    }
}
