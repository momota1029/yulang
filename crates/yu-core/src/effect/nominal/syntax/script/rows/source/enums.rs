//! §4. Only declarations with one non-recursive parameter. Nullary
//! alternatives contribute no payload. Opening a constructor as a
//! function uses the same payload port as constructing the value.
use super::*;

impl Source<'_, '_> {
    pub(super) fn enum_case(&mut self, block: &Node, subject: &Node, now: Id) -> Option<Id> {
        use super::super::super::super::case_table;
        let types = self.d.types_at(block);
        let mut owner = None;
        let mut covered = std::collections::HashSet::new();
        let mut wildcard = false;
        let item = self.g.port();
        let result = self.g.port();
        let value = self.expr(subject, now)?;
        let mut join = None;
        for arm in block.children().filter(|n| n.kind() == K::CaseArm) {
            let (pattern, guard, body) = control::case_arm(&arm).ok()?;
            if one(&pattern, K::IdentifierPattern)
                .is_ok_and(|n| identifier(&n).is_ok_and(|x| x == "_"))
            {
                if let Some(test) = guard {
                    self.condition(now, |s, r| s.expr(&test, r))?;
                } else {
                    wildcard = true;
                }
                let out = self.branch(&body, now, &mut join)?;
                self.g.flow(out, result);
                continue;
            }
            let pat = case_table::constructor(types, &pattern, body, owner).ok()?;
            if owner.is_none() {
                if types.layout(pat.owner).0 != 1 {
                    return None;
                }
                let name = types.enum_name(pat.owner).into();
                let expected = self.g.variant(
                    Head {
                        owner: Nominal::Enum(pat.owner),
                        layout: None,
                        name,
                    },
                    item,
                    false,
                );
                self.g.flow(value, expected);
                owner = Some(pat.owner);
            }
            let mut scope = self.params.clone();
            if let Some(binding) = pat.binder {
                scope.insert(binding, item);
            }
            let mut nested = self.scoped(&scope);
            if let Some(test) = guard {
                nested.condition(now, |s, r| s.expr(&test, r))?;
            } else {
                covered.insert(pat.tag);
            }
            let out = nested.branch(&pat.rhs, now, &mut join)?;
            self.g.flow(out, result);
        }
        if !wildcard && covered.len() != types.count(owner?) {
            self.schedule.invalid = Some(
                self.d
                    .locate(subject, error(subject, Cause::NonExhaustiveCase)),
            );
            return None;
        }
        Some(result)
    }

    pub(super) fn constructor(&mut self, key: crate::effect::nominal::Key) -> Option<Id> {
        let types = &self.d.types;
        if types.layout(key.owner).0 != 1 {
            return None;
        }
        let head = Head {
            owner: Nominal::Enum(key.owner),
            layout: None,
            name: types.enum_name(key.owner).into(),
        };
        let item = self.g.port();
        let result = self.g.variant(head, item, true);
        if types.unary(key) {
            let row = self.g.row();
            Some(self.g.arrow(item, result, row))
        } else {
            Some(result)
        }
    }
}

pub(super) fn annotation(d: &Driver<'_>, ty: &Node) -> Option<(Head, Bound)> {
    let mut args = ty.children().peekable();
    args.next_if(|p| p.kind() == K::BracketRow);
    let arg = args.next().filter(|p| p.kind() == K::TypeApplyArgument)?;
    if args.next().is_some() {
        return None;
    }
    let name = identifier(ty).ok()?;
    let owner = d.types_at(ty).owner(&name)?;
    if d.types.layout(owner).0 != 1 {
        return None;
    }
    let item = primitive(d, &one(&arg, K::TypeExpression).ok()?)?;
    Some((
        Head {
            owner: Nominal::Enum(owner),
            layout: None,
            name: name.into(),
        },
        item,
    ))
}
