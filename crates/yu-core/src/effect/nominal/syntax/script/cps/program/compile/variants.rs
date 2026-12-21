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
    pub(super) fn declare_enum(&mut self, n: &Node) -> Check<()> {
        let owner = identifier(n)?;
        for part in n.children() {
            match part.kind() {
                K::DeclarationTypeParameterList => continue,
                K::EnumVariant => {
                    let name = identifier(&part)?;
                    let mut fields = Vec::new();
                    let mut grants = Vec::new();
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
                    let unary = !fields.is_empty();
                    let key = qualified(Some(&owner), &name);
                    if fields.len() > 64 {
                        return Err(unsupported(&part));
                    }
                    let tag = self.tag(&key, grants);
                    if fields.len() > 1 || fields.iter().any(Option::is_some) {
                        self.product_constructor(key, tag, fields)?;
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

    fn tag(&mut self, name: &str, grants: Vec<Option<usize>>) -> u32 {
        let id = self.p.tags.len() as u32;
        self.p.tags.push(Arc::new(Tag {
            name: name.into(),
            grants: grants.into_boxed_slice(),
        }));
        self.labels.insert(name.to_string(), id);
        id
    }

    fn product_constructor(
        &mut self,
        name: String,
        tag: u32,
        fields: Vec<Option<Shape>>,
    ) -> Check<()> {
        let params = fields
            .iter()
            .map(|_| bindings::Param::transparent())
            .collect::<Vec<_>>();
        let id = self.reserve(&params);
        self.constructors.insert(name, id);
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
        Ok(())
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
        fail: &mut Vec<usize>,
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
                let (owner, name) =
                    if let Some(path) = parts.next_if(|part| part.kind() == K::PatternPathTail) {
                        (Some(name), identifier(&path)?)
                    } else {
                        (None, name.to_string())
                    };
                if self.variant(owner, &name).is_none() {
                    return Ok(false);
                }
                qualified(owner, &name)
            }
            _ => return Ok(false),
        };
        let top = self.top;
        let test = self.project(top, x, Projection::Tag(name.into()));
        fail.push(self.emit(Instr::Unless(test, 0)));
        self.top = top;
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
        if !patterns.is_empty() {
            let payload = self.project(self.top, x, Projection::Payload);
            for (i, pat) in patterns.iter().enumerate() {
                let value = if patterns.len() == 1 {
                    payload
                } else {
                    self.project(self.top, payload, Projection::Item(i))
                };
                self.pattern(pat, value, fail, d + 1)?;
            }
        }
        Ok(true)
    }
}
