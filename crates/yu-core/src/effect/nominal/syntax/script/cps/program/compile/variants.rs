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

    pub(super) fn constructor(&mut self, name: &str, unary: bool) -> Src {
        let id = self.p.tags.len() as u32;
        self.p.tags.push(Tag {
            name: name.into(),
            permission: self.variant_rows.get(name).copied(),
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
        if let Some(tail) = parts.next() {
            if !matches!(
                tail.kind(),
                K::PatternCallTail | K::PatternMlApplicationTail
            ) || parts.next().is_some()
            {
                return Err(unsupported(&tail));
            }
            let payload = self.project(self.top, x, Projection::Payload);
            if acts::empty_call(&tail).is_err() {
                let pat = one(&tail, K::Pattern)?;
                self.pattern(&pat, payload, fail, d + 1)?;
            }
        }
        Ok(true)
    }
}
