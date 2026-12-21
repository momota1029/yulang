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
                    let unary = part.first_child().is_some();
                    if let Some(ty) = part.first_child()
                        && let Some(row) = ty.descendants().find(|n| n.kind() == K::BracketRow)
                    {
                        let names = bindings::visible(&row)?;
                        let id = self.permission(&names);
                        self.variant_rows.insert(qualified(Some(&owner), &name), id);
                    }
                    let types = part.children().collect::<Vec<_>>();
                    if types.len() > 1
                        || types
                            .first()
                            .is_some_and(|ty| conversion::shape(self.facts, ty).is_some())
                    {
                        if types.len() > 64
                            || types.iter().any(|ty| {
                                ty.kind() != K::TypeExpression
                                    || ty.descendants().any(|n| n.kind() == K::TypeArrowTail)
                            })
                        {
                            return Err(unsupported(&part));
                        }
                        self.product_constructor(qualified(Some(&owner), &name), &types)?;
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

    fn product_constructor(&mut self, name: String, types: &[Node]) -> Check<()> {
        let params = types
            .iter()
            .map(|_| bindings::Param::transparent())
            .collect::<Vec<_>>();
        let id = self.reserve(&params);
        let tag = self.p.tags.len() as u32;
        self.p.tags.push(Tag {
            name: name.as_str().into(),
            columns: types.len() > 1,
            permission: None,
        });
        self.constructors.insert(name, id);
        self.function_code(id, &params, None, None, 0, |c| {
            let dst = c.top;
            let xs = types
                .iter()
                .enumerate()
                .map(|(i, ty)| {
                    let target = conversion::shape(c.facts, ty);
                    c.cast(Src::Local(i as u32 + 1), target)
                })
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
        let id = self.p.tags.len() as u32;
        self.p.tags.push(Tag {
            name: name.into(),
            permission: self.variant_rows.get(name).copied(),
            columns: false,
        });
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
