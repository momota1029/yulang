//! An enum constructor is identified by both the declaring family and
//! its label. Symbols have a separate namespace. Unqualified names in
//! patterns are binders unless a constructor is in scope (§3b.2).
use super::*;

pub(super) fn qualified(owner: Option<&str>, name: &str) -> String {
    let family = owner.unwrap_or(if matches!(name, "ok" | "err") {
        "result"
    } else {
        "opt"
    });
    format!("{family}::{name}")
}

impl Compiler<'_> {
    // Imported map bodies and the Fold implementation share the
    // same private enum. Never open it in the script's namespace.
    pub(super) fn ordered_declarations(&mut self) -> Check<()> {
        const MAP: &str = "std::data::map";
        if let Some(root) = self.bundled.loaded.get(MAP) {
            for item in root.children().filter(|n| n.kind() == K::EnumDeclaration) {
                self.declare_enum_as(&item, format!("{MAP}::{}", identifier(&item)?))?;
            }
        }
        Ok(())
    }

    fn opened_family(&self, site: &Node, name: &str) -> Check<Option<String>> {
        // Local globs have already been resolved by the checker. Use
        // its complete scope for both patterns and value references,
        // including ambiguity diagnostics and shadowing by definitions.
        if !self.library.compiling
            && !self.facts.enum_imports.is_empty()
            && let Some(key) = self.facts.types.resolve(site, None)?
            && let Some((family, _)) = self.facts.types.variant(key)
            && self.variants.contains_key(family)
        {
            return Ok(Some(family.to_owned()));
        }
        let Some(module) = self.library.owner.as_deref() else {
            return Ok(None);
        };
        let Some(family) = self.bundled.opened_family(module, site, name)? else {
            return Ok(None);
        };
        let full = format!("{module}::{family}");
        if !self.variants.contains_key(&full) {
            return Err(unsupported(site));
        }
        Ok(Some(full))
    }

    pub(super) fn bare_variant(&self, site: &Node, name: &str) -> Check<Option<(String, bool)>> {
        let owner = self.opened_family(site, name)?;
        Ok(self
            .variant(owner.as_deref(), name)
            .map(|unary| (qualified(owner.as_deref(), name), unary)))
    }

    pub(super) fn declare_enum(&mut self, n: &Node) -> Check<()> {
        self.declare_enum_as(n, identifier(n)?)
    }

    pub(super) fn declare_enum_as(&mut self, n: &Node, owner: String) -> Check<()> {
        for part in n.children() {
            match part.kind() {
                K::DeclarationTypeParameterList | K::DerivesClause => continue,
                K::EnumVariant => {
                    let name = identifier(&part)?;
                    let mut fields = Vec::new();
                    let mut grants = Vec::new();
                    if self.named_variant(&part) {
                        fields.push(self.tag_payload(&part)?);
                        grants.push(None);
                    } else {
                        for item in part.children() {
                            let ty = match item.kind() {
                                K::TypeExpression => item,
                                K::StructField if tokens(&item).next().is_none() => {
                                    one(&item, K::TypeExpression)?
                                }
                                _ => return Err(unsupported(&item)),
                            };
                            fields.push(self.argument_shape(&ty, 0)?);
                            grants.push(self.field_grant(Some(&ty))?);
                        }
                    }
                    let unary = !fields.is_empty();
                    let key = qualified(Some(&owner), &name);
                    if fields.len() > 64 {
                        return Err(unsupported(&part));
                    }
                    let tag = self.tag(&key, grants);
                    if self.named_variant(&part) {
                        let mut named = Vec::new();
                        for field in part.children() {
                            let ty = one(&field, K::TypeExpression)?;
                            named.push((identifier(&field)?.into(), self.field_grant(Some(&ty))?));
                        }
                        Arc::get_mut(&mut self.p.tags[tag as usize]).unwrap().named = named.into();
                    }
                    if n.kind() == K::ErrorDeclaration && fields.len() > 1 {
                        // The operation consumes one tuple. Constructing
                        // that error as a value has the same domain.
                        let shape = fields
                            .iter()
                            .any(Option::is_some)
                            .then(|| Shape::Tuple(fields.into()));
                        fields = vec![shape];
                    }
                    if fields.len() > 1 || fields.iter().any(Option::is_some) {
                        let id = self.product_constructor(tag, fields)?;
                        self.constructors.insert(key, id);
                    }
                    self.variants
                        .entry(owner.clone())
                        .or_default()
                        .insert(name, unary);
                }
                _ => return Err(unsupported(&part)),
            }
        }
        Ok(())
    }

    fn named_variant(&self, part: &Node) -> bool {
        part.first_child()
            .is_some_and(|n| n.kind() == K::StructField && tokens(&n).next().is_some())
    }

    pub(super) fn tag_payload(&mut self, part: &Node) -> Check<Option<Shape>> {
        if self.named_variant(part) {
            let mut fields = Vec::new();
            for field in part.children() {
                let name = identifier(&field)?;
                self.fields.insert(name.clone());
                fields.push(Field {
                    name: name.into(),
                    optional: false,
                    shape: self.argument_shape(&one(&field, K::TypeExpression)?, 0)?,
                });
            }
            return Ok(Some(Shape::Record(fields.into())));
        }
        let mut parts = Vec::new();
        for field in part.children() {
            let ty = if field.kind() == K::StructField {
                one(&field, K::TypeExpression)?
            } else {
                field
            };
            parts.push(self.argument_shape(&ty, 0)?);
        }
        if parts.len() == 1 {
            Ok(parts.pop().unwrap())
        } else {
            Ok(parts
                .iter()
                .any(Option::is_some)
                .then(|| Shape::Tuple(parts.into())))
        }
    }

    pub(super) fn variant(&self, owner: Option<&str>, name: &str) -> Option<bool> {
        if let Some(owner) = owner
            && let Some(user) = self.variants.get(owner)
        {
            return user.get(name).copied();
        }
        if self.lib.standard_entry {
            match (owner, name) {
                (None | Some("opt"), "nil") => Some(false),
                (None | Some("opt"), "just") | (None | Some("result"), "ok" | "err") => Some(true),
                _ => None,
            }
        } else {
            None
        }
    }

    pub(super) fn tag(&mut self, name: &str, grants: Vec<Option<usize>>) -> u32 {
        let id = self.p.tags.len() as u32;
        self.p.tags.push(Arc::new(Tag {
            error: None,
            comparison: None,
            named: Box::default(),
            name: name.into(),
            grants: grants.into_boxed_slice(),
        }));
        self.labels.insert(name.to_string(), id);
        id
    }

    pub(super) fn product_constructor(
        &mut self,
        tag: u32,
        fields: Vec<Option<Shape>>,
    ) -> Check<u32> {
        let params = fields
            .iter()
            .map(|_| bindings::Param::transparent())
            .collect::<Vec<_>>();
        let id = self.reserve(&params);
        if fields.len() > 1 && fields.iter().all(Option::is_none) {
            self.p.functions[id as usize].entry = Entry::Variant(tag);
        }
        if !self.p.tags[tag as usize].named.is_empty() {
            self.p.functions[id as usize].records = 1;
        }
        self.function_code(id, &params, None, None, 0, |c| {
            let dst = c.top;
            let xs = fields
                .into_iter()
                .enumerate()
                .map(|(i, ty)| c.cast(Src::Local(i as u32 + 1), ty))
                .collect::<Vec<_>>();
            let x = if let &[x] = xs.as_slice() {
                x
            } else {
                let args = c.args(&xs);
                c.build(dst, Product::Tuple(args))
            };
            Ok(c.produce(dst, Instr::Tag(dst, tag, Some(x))))
        })?;
        Ok(id)
    }

    pub(super) fn constructor(&mut self, name: &str, unary: bool) -> Src {
        if let Some(&id) = self.constructors.get(name) {
            return Src::Function(id);
        }
        let id = self
            .labels
            .get(name)
            .copied()
            .unwrap_or_else(|| self.tag(name, Vec::new()));
        if unary {
            Src::Constructor(id)
        } else {
            self.produce(self.top, Instr::Tag(self.top, id, None))
        }
    }

    pub(super) fn variant_pattern(
        &mut self,
        p: &Node,
        x: Src,
        fail: &mut Miss,
        d: usize,
    ) -> Check<bool> {
        let mut parts = p.children().peekable();
        let Some(head) = parts.next() else {
            return Err(unsupported(p));
        };
        let name = match head.kind() {
            K::SymbolPattern => format!(":{}", identifier(&head)?),
            K::IdentifierPattern => {
                let Some(name) = plain_identifier(&head) else {
                    return Ok(false);
                };
                let full;
                let opened;
                let (owner, name) = if let Some(path) =
                    parts.next_if(|part| part.kind() == K::PatternPathTail)
                {
                    let (owner, leaf) = crate::effect::nominal::syntax::script::linked::member(
                        name.into(),
                        path,
                        std::iter::from_fn(|| parts.next_if(|n| n.kind() == K::PatternPathTail)),
                    )?;
                    full = owner;
                    (Some(self.variant_owner(&full)), identifier(&leaf)?)
                } else {
                    opened = self.opened_family(&head, name)?;
                    (opened.as_deref(), name.to_string())
                };
                // A bare binding under e.g. 'err err' can have the
                // spelling of a unary prelude constructor.
                if self
                    .variant(owner, &name)
                    .is_none_or(|unary| unary && owner.is_none() && parts.peek().is_none())
                {
                    return Ok(false);
                }
                qualified(owner, &name)
            }
            _ => return Ok(false),
        };
        let mut patterns = Vec::new();
        for tail in parts {
            if !matches!(
                tail.kind(),
                K::PatternCallTail | K::PatternMlApplicationTail
            ) {
                return Err(unsupported(&tail));
            }
            for pat in tail.children() {
                if pat.kind() != K::Pattern {
                    return Err(unsupported(&pat));
                }
                patterns.push(pat);
            }
        }
        // A declared multi-argument constructor supplies one complete tuple.
        // Only simple names can share a single extraction before the arm.
        // Keep tests, casts, aliases and refutable patterns in source order.
        let product = patterns.len() > 1
            && self
                .constructors
                .get(&name)
                .is_some_and(|&id| self.p.functions[id as usize].arity == patterns.len())
            && patterns.iter().all(|p| {
                let mut children = p.children();
                children.next().is_some_and(|v| {
                    v.kind() == K::IdentifierPattern && plain_identifier(&v).is_some()
                }) && children.next().is_none()
            });
        let ignore = |p: &Node| {
            p.first_child()
                .is_some_and(|n| plain_identifier(&n) == Some("_"))
        };
        // Matching nothing needs only the tag. A compact product
        // can supply a short, private register window directly, even
        // when some of those registers have no source-level name.
        let mut selected = patterns.iter().enumerate().filter(|(_, p)| !ignore(p));
        let first = product.then(|| selected.next()).flatten();
        let skip = product && first.is_none();
        let arm = self.p.cases.len();
        self.p.cases.push(TagCase {
            name: name.into(),
            payload: (!skip && !patterns.is_empty()).then_some(self.top),
            private: false,
        });
        fail.sites.push(self.emit(Instr::Case(x, arm as u32, 0)));
        if let Some((i, pat)) = first
            && selected.next().is_none()
        {
            // The sole field replaces the private tuple immediately.
            let value = self.project(self.top, Src::Local(self.top), Projection::Item(i));
            self.pattern(pat, value, fail, d + 1)?;
        } else if product && !skip && (patterns.len() <= 6 || !patterns.iter().any(ignore)) {
            let start = self.top;
            let len = patterns.len() as u32;
            self.emit(Instr::Unpack(start, Src::Local(start), len));
            self.top += len;
            for (i, pat) in patterns.iter().enumerate() {
                if !ignore(pat) {
                    self.pattern(pat, Src::Local(start + i as u32), fail, d + 1)?;
                }
            }
        } else if !skip && !patterns.is_empty() {
            let payload = Src::Local(self.top);
            self.top += 1;
            for (i, pat) in patterns.iter().enumerate() {
                if product && ignore(pat) {
                    continue;
                }
                let value = if patterns.len() == 1 {
                    payload
                } else {
                    self.project(self.top, payload, Projection::Item(i))
                };
                self.pattern(pat, value, fail, d + 1)?;
            }
        }
        // A failing subpattern must leave the original subject for
        // later arms, even if their constructor has the same name.
        if fail.private.as_ref() == Some(p) && fail.sites.len() == 1 {
            self.p.cases[arm].private = true;
        }
        Ok(true)
    }
}
