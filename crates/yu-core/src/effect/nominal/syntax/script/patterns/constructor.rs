//! A nominal pattern can inspect a dynamic column, record field, or
//! constructor argument. Keep the remaining tests and the guard shared.
use super::*;

pub(in super::super) struct Constructor {
    pub tag: Tag,
    pub payload: Vec<Node>,
    pub aliases: Vec<(String, Node)>,
}

impl Constructor {
    fn aliases(mut self, tails: impl Iterator<Item = Node>) -> Check<Option<Self>> {
        for tail in tails {
            if tail.kind() != K::PatternAliasTail {
                return Ok(None);
            }
            let name = identifier(&tail)?;
            if name != "_" {
                self.aliases.push((name, tail));
            }
        }
        Ok(Some(self))
    }
}

impl Driver<'_> {
    // A constructor inside a product uses the same declaration identity
    // as a top-level nominal pattern, including imported short names.
    pub(in super::super) fn nested_constructor(&self, pat: &Node) -> Check<Option<Constructor>> {
        self.constructor_prefix(pat, false)
    }

    // A source alternative or a written type may continue after the
    // constructor. Only the binding prechecks may inspect its prefix.
    pub(in super::super) fn nominal_payload_constructor(
        &self,
        pat: &Node,
    ) -> Check<Option<Constructor>> {
        self.constructor_prefix(pat, true)
    }

    fn constructor_prefix(&self, pat: &Node, source_prefix: bool) -> Check<Option<Constructor>> {
        let mut parts = pat.children().peekable();
        if let Some(group) = parts.next_if(|n| n.kind() == K::ParenthesizedPattern) {
            if product::comma(&group)
                || !parts
                    .peek()
                    .is_some_and(|n| n.kind() == K::PatternAliasTail)
            {
                return Ok(None);
            }
            let Ok(pattern) = one(&group, K::Pattern) else {
                return Ok(None);
            };
            let Some(inner) = self.nested_constructor(&ungroup(&pattern))? else {
                return Ok(None);
            };
            return inner.aliases(parts);
        }
        let Some(head) = parts.next_if(|n| n.kind() == K::IdentifierPattern) else {
            return Ok(None);
        };
        let path = parts
            .next_if(|n| n.kind() == K::PatternPathTail)
            .map(|tail| {
                linked::member(
                    identifier(&head)?,
                    tail,
                    std::iter::from_fn(|| parts.next_if(|n| n.kind() == K::PatternPathTail)),
                )
            })
            .transpose()?;
        let mut payload = Vec::new();
        if let Some(call) = parts.next_if(|p| p.kind() == K::PatternCallTail) {
            for arg in call.children() {
                if arg.kind() != K::Pattern {
                    return Err(unsupported(&arg));
                }
                payload.push(arg);
            }
            if payload.is_empty() {
                return Err(error(pat, Cause::Arity));
            }
        } else {
            while let Some(arg) = parts.next_if(|p| p.kind() == K::PatternMlApplicationTail) {
                payload.push(one(&arg, K::Pattern)?);
            }
        }
        if source_prefix {
            parts.next_if(|n| {
                matches!(
                    n.kind(),
                    K::PatternAlternationTail | K::PatternTypeAnnotation
                )
            });
        }
        if parts
            .peek()
            .is_some_and(|n| n.kind() != K::PatternAliasTail)
            || (payload.is_empty()
                && path.is_none()
                && !spellings(&head.green()).any(|(k, _)| k == K::Identifier))
        {
            return Ok(None);
        }
        let types = self.types_at(&head);
        let tag = if let Some((owner, leaf)) = path {
            let variant = identifier(&leaf)?;
            if let Some(id) = types.family(&owner, &head)? {
                Tag::Enum(
                    types
                        .constructor(id, &variant)
                        .ok_or_else(|| error(&leaf, Cause::Unknown(variant)))?,
                )
            } else {
                let catalog = &self.effects.catalog;
                let id = catalog
                    .operation(&owner, &variant, &head)?
                    .filter(|&id| catalog.is_error_variant(id))
                    .ok_or_else(|| error(&head, Cause::Unknown(owner)))?;
                Tag::Error(id)
            }
        } else {
            match types.resolve(&head, None)? {
                Some(key) => Tag::Enum(key),
                None if payload.is_empty() => return Ok(None),
                None => return Err(error(&head, Cause::Unknown(identifier(&head)?))),
            }
        };
        let arity = match &tag {
            Tag::Enum(key) if types.view_branch(*key) => 2,
            Tag::Enum(key) => self
                .attached
                .variants
                .get(&tag)
                .map(|name| &self.shapes[name])
                .filter(|shape| shape.positional)
                .map_or_else(
                    || usize::from(types.unary(*key)),
                    |shape| shape.ordered.len(),
                ),
            Tag::Error(id) => usize::from(!self.effects.catalog.nullary(*id)),
            _ => unreachable!(),
        };
        if arity != payload.len() {
            return Err(error(pat, Cause::Arity));
        }
        Constructor {
            tag,
            payload,
            aliases: Vec::new(),
        }
        .aliases(parts)
    }

    pub(super) fn match_constructor(
        &mut self,
        env: &Env,
        subject: &Data,
        pat: &Node,
        tag: &Tag,
        pattern: &[Node],
    ) -> Check<Match> {
        if let Data::Variant(slot, origin) = subject {
            // Open only the selected constructor. A miss has no binding
            // product. Never lets merge keep the successful branch's
            // slots unread until its test succeeds (§3b.3).
            let mut optional = Vec::new();
            let result = self.dispatch_variant(*slot, origin.clone(), pat, |d, v| {
                let part = d.match_constructor(env, &v, pat, tag, pattern)?;
                if part.impossible() {
                    return Ok(Data::Tuple(vec![bit(false), Data::Never(None)].into()));
                }
                optional.extend(part.optional);
                let bound = Data::Record(None, Rc::new(part.bindings.into_iter().collect()));
                Ok(Data::Tuple(vec![part.test, bound].into()))
            })?;
            let Data::Tuple(fields) = result else {
                return Err(mismatch(pat));
            };
            let mut found = Match {
                test: fields[0].clone(),
                bindings: BTreeMap::new(),
                total: false,
                optional,
                refuted: matches!(fields[1], Data::Never(_)).then_some(Refuted::Unavailable),
            };
            if let Data::Record(_, values) = &fields[1] {
                found
                    .bindings
                    .extend(values.iter().map(|(k, v)| (k.clone(), v.clone())));
            }
            return Ok(found);
        }
        let Data::Symbol(actual, value) = subject else {
            return Err(mismatch(pat));
        };
        let matched = self.same_constructor(tag, actual, pat)?;
        if matched && let Some(payload) = value {
            let [arg] = pattern else {
                let Data::Tuple(items) = payload.as_ref() else {
                    return Err(mismatch(pat));
                };
                if items.len() != pattern.len() {
                    return Err(error(pat, Cause::Arity));
                }
                return self.match_product(env, payload, Some(items), pattern.iter().cloned());
            };
            if let Some(name) = self.payload_binder(arg) {
                return Ok(Match {
                    test: bit(true),
                    bindings: BTreeMap::from([(name, payload.as_ref().clone())]),
                    total: true,
                    optional: vec![],
                    refuted: None,
                });
            }
            return self.match_pattern(env, payload, arg);
        }
        Ok(Match {
            test: bit(matched),
            bindings: BTreeMap::new(),
            total: matched,
            optional: vec![],
            refuted: (!matched).then_some(Refuted::Unavailable),
        })
    }
}
