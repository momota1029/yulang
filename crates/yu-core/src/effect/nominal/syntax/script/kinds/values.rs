//! Check concrete storage at the specialization boundary, including an
//! application the row solver could not project. No constructor is stored
//! in the executed value. Each partial application owns its substitutions.
use super::*;

type Vars = HashMap<String, Term>;

impl Driver<'_> {
    fn represented_type(&self, value: &Data, budget: Budget<'_>) -> Option<Term> {
        use Constructor as C;
        let mut budget = budget;
        let scalar = |b| Term::known(C::Scalar(b));
        Some(match value {
            Data::Tuple(xs) if xs.is_empty() => Term::known(C::Unit),
            Data::Tuple(xs) => Term::of(
                C::Tuple(xs.len()),
                xs.iter()
                    .map(|x| self.represented_type(x, budget.descend()?))
                    .collect::<Option<_>>()?,
            ),
            Data::Record(Some(name), fields) => {
                let shape = self.shapes.get(name)?;
                let layout = self.attached.layouts.get(name)?;
                let mut args = vec![Term::hole(); layout.arity];
                if !args.is_empty() {
                    let mut vars = Vars::new();
                    for (label, _) in &shape.ordered {
                        let ty = &shape.types[label];
                        if ty
                            .last_child()
                            .is_some_and(|n| n.kind() == K::TypeArrowTail)
                        {
                            continue;
                        }
                        let Ok(pattern) = Term::read(self, ty) else {
                            continue;
                        };
                        let Some(field) = fields.get(label) else {
                            continue;
                        };
                        let Some(actual) = self.represented_type(field, budget.descend()?) else {
                            continue;
                        };
                        if !pattern.constrain(&actual, &mut vars) {
                            return None;
                        }
                    }
                    for (name, term) in vars {
                        if let Some(i) = shape.slot(&name) {
                            args[i] = term;
                        }
                    }
                }
                Term::of(C::Structure(layout.id), args)
            }
            Data::Symbol(tag @ (Tag::Ok(_) | Tag::Err), Some(item)) => {
                let owner = self.lib.exports.owner("result")?;
                let mut args = vec![Term::hole(); 2];
                args[usize::from(matches!(tag, Tag::Err))] =
                    self.represented_type(item, budget.descend()?)?;
                Term::of(C::Enum(owner), args)
            }
            Data::Symbol(Tag::Enum(key), payload) => {
                let (n, slots) = self.types.layout(key.owner);
                let mut args = vec![Term::hole(); n];
                if let (Some(p), Some(i)) = (payload, slots[key.tag]) {
                    args[i] = self.represented_type(p, budget.descend()?)?;
                }
                Term::of(C::Enum(key.owner), args)
            }
            Data::Sequence(i) => Term::of(
                C::List,
                vec![
                    self.fixed_list(*i)
                        .or_else(|| self.list_tag(*i))
                        .map_or_else(Term::hole, scalar),
                ],
            ),
            Data::List(xs) => Term::of(
                C::List,
                vec![match xs.first() {
                    Some(x) => self.represented_type(x, budget.descend()?)?,
                    None => Term::hole(),
                }],
            ),
            Data::Columns(_) | Data::Packed(_) => Term::of(C::List, vec![Term::hole()]),
            Data::Never(_) | Data::Inferred(_, None) => Term::hole(),
            _ => scalar(value.upper_tag()?),
        })
    }

    pub(in super::super) fn check_application(
        &self,
        arg: &Data,
        ty: &Node,
        site: &Node,
        vars: &mut Vars,
    ) -> Check<()> {
        let written = Term::read(self, ty)?;
        let actual = self
            .represented_type(arg, Budget::new(&mut 4096))
            .ok_or_else(|| unsupported(ty))?;
        if written.constrain(&actual, vars) {
            Ok(())
        } else {
            Err(mismatch(site))
        }
    }
}

impl Registry {
    pub(in super::super) fn contains_alias(&self, d: &Driver<'_>, ty: &Node) -> bool {
        !self.expansions.is_empty()
            && !ty.children().any(|x| x.kind() == K::TypeArrowTail)
            && ty.descendants().any(|part| {
                part.kind() == K::TypeExpression && d.attached.aliases.applied_at(&part).is_some()
            })
    }

    pub(in super::super) fn annotation(&self, d: &Driver<'_>, ty: &Node) -> bool {
        if !self.active {
            return false;
        }
        applied(ty)
            || self.contains_alias(d, ty)
            || !self.higher.is_empty()
                && arguments(ty).next().is_some()
                && Constructor::at(d, ty).is_some_and(|owner| self.higher.contains_key(&owner))
    }
}
