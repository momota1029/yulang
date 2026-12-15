//! §4. Constructors of non-recursive parameters. Nullary
//! alternatives contribute no payload. Opening a constructor as a
//! function uses the same payload port as constructing the value.
use super::*;

// One port per parameter, including those absent from a given tag.
// Never conflate the success and failure payloads of result.
pub(super) fn multiple(
    g: &mut Graph,
    owner: usize,
    name: &str,
    items: &[Id],
    provided: bool,
) -> Id {
    let args = g.port();
    g.product(
        args,
        items
            .iter()
            .enumerate()
            .map(|(i, &v)| (Field::Index(i), v))
            .collect(),
        provided,
    );
    g.variant(
        Head {
            owner: Nominal::MultiEnum(owner),
            name: name.into(),
            layout: None,
        },
        args,
        provided,
    )
}

impl Source<'_, '_> {
    pub(super) fn initializer(
        &mut self,
        pattern: Option<&Node>,
        rhs: &Node,
        now: Id,
    ) -> Option<Id> {
        let expected = pattern
            .and_then(|p| p.children().find(|c| c.kind() == K::PatternTypeAnnotation))
            .and_then(|a| a.first_child());
        let catalog = &self.d.effects.catalog;
        let Some((id, parts)) = catalog.error_binding(rhs, expected.as_ref()).ok()? else {
            return self.expr(rhs, now);
        };
        let name = catalog.error_owner(id).to_owned();
        let (parent, arity) = catalog.family(&name, &parts[0])?;
        if arity > 1 {
            return None;
        }
        let input = catalog.error_input(id)?;
        let value = match effects::Catalog::error_args(&parts).first() {
            None if catalog.nullary(id) => self.g.literal(Bound::UNIT),
            Some(arg) if arg.kind() == K::CallTail && arg.first_child().is_none() => {
                self.g.literal(Bound::UNIT)
            }
            Some(arg) => self.actual(&single(arg).ok()?, now)?,
            None => {
                self.schedule.invalid = Some(self.d.locate(rhs, error(rhs, Cause::Arity)));
                return None;
            }
        };
        let item = if input == Payload::Parameter(0) {
            value
        } else {
            self.require_payload(value, input)?;
            self.g.literal(Bound::NEVER)
        };
        Some(self.g.variant(
            Head {
                owner: Nominal::Error {
                    parent,
                    unary: arity == 1,
                },
                name: name.into(),
                layout: None,
            },
            item,
            true,
        ))
    }

    pub(super) fn enum_case(&mut self, block: &Node, subject: &Node, now: Id) -> Option<Id> {
        use super::super::super::super::case_table;
        let types = self.d.types_at(block);
        let mut owner = None;
        let mut covered = std::collections::HashSet::new();
        let mut wildcard = false;
        let mut items = Vec::new();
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
                let arity = types.layout(pat.owner).0;
                if arity == 0 {
                    return None;
                }
                items = (0..arity).map(|_| self.g.port()).collect();
                let name = types.enum_name(pat.owner);
                let expected = if arity == 1 {
                    self.g.variant(
                        Head {
                            owner: Nominal::Enum(pat.owner),
                            layout: None,
                            name: name.into(),
                        },
                        items[0],
                        false,
                    )
                } else {
                    multiple(self.g, pat.owner, name, &items, false)
                };
                self.g.flow(value, expected);
                owner = Some(pat.owner);
            }
            let mut scope = self.params.clone();
            if let Some(binding) = pat.binder {
                scope.insert(binding, *items.get(pat.field?)?);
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
        let (arity, layout) = types.layout(key.owner);
        if arity == 0 {
            return None;
        }
        if arity > 1 {
            let items = (0..arity).map(|_| self.g.port()).collect::<Vec<_>>();
            let out = multiple(self.g, key.owner, types.enum_name(key.owner), &items, true);
            if let Some(idx) = layout[key.tag] {
                let row = self.g.row();
                return Some(self.g.arrow(items[idx], out, row));
            }
            return Some(out);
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
