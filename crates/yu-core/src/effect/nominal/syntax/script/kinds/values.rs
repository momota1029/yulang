//! Check concrete storage at the specialization boundary, including an
//! application the row solver could not project. No constructor is stored
//! in the executed value. Each partial application owns its substitutions.
use super::*;

type Vars = HashMap<String, Term>;

impl Driver<'_> {
    pub(in super::super) fn cast_type(&self, value: &Data, site: &Node) -> Option<Term> {
        let mut left = 4096;
        self.represented_type(value, site, Budget::new(&mut left), None)
    }

    fn represented_type(
        &self,
        value: &Data,
        site: &Node,
        budget: Budget<'_>,
        expected: Option<&Term>,
    ) -> Option<Term> {
        use Constructor as C;
        // An any leaf has no required storage format. Stop before
        // inspecting its contents, which may have no constructor at all
        // (for example an anonymous record). Casts have no expected view.
        if expected.is_some_and(|t| t.head == Head::Known(C::Top)) {
            return Some(Term::known(C::Top));
        }
        let child = |c, i: usize| {
            expected
                .filter(|t| t.head == Head::Known(c))
                .and_then(|t| t.args.get(i))
        };
        let mut budget = budget;
        let scalar = |b| Term::known(C::Scalar(b));
        Some(match value {
            Data::Variant(slot, _) => {
                // A closed recursive enum carries its owner in the table.
                // Inspecting its recipes would unfold the same type again.
                if let Some(id) = self.stored_tree_owner(*slot) {
                    return Some(Term::known(C::Enum(id)));
                }
                let mut common = Term::hole();
                for alternative in self.choice_samples(value, site).ok()? {
                    let t =
                        self.represented_type(&alternative, site, budget.descend()?, expected)?;
                    if !common.refine(&t) {
                        return None;
                    }
                }
                common
            }
            Data::Tuple(xs) if xs.is_empty() => Term::known(C::Unit),
            Data::Tuple(xs) => Term::of(
                C::Tuple(xs.len()),
                xs.iter()
                    .enumerate()
                    .map(|(i, x)| {
                        self.represented_type(
                            x,
                            site,
                            budget.descend()?,
                            child(C::Tuple(xs.len()), i),
                        )
                    })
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
                        let Some(actual) =
                            self.represented_type(field, site, budget.descend()?, Some(&pattern))
                        else {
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
                let i = usize::from(matches!(tag, Tag::Err));
                args[i] =
                    self.represented_type(item, site, budget.descend()?, child(C::Enum(owner), i))?;
                Term::of(C::Enum(owner), args)
            }
            Data::Symbol(Tag::Enum(key), payload) => {
                let (n, slots) = self.types.layout(key.owner);
                let mut args = vec![Term::hole(); n];
                if let (Some(p), Some(i)) = (payload, slots[key.tag]) {
                    args[i] = self.represented_type(
                        p,
                        site,
                        budget.descend()?,
                        child(C::Enum(key.owner), i),
                    )?;
                } else if let Some(p) = payload
                    && self.attached.kinds.enum_fields.contains_key(&key.owner)
                {
                    let shape = self
                        .shapes
                        .get(self.attached.variants.get(&Tag::Enum(*key))?)?;
                    let mut vars = Vars::new();
                    for (i, (label, _)) in shape.ordered.iter().enumerate() {
                        let field = if !shape.positional {
                            let Data::Record(_, fields) = p.as_ref() else {
                                return None;
                            };
                            fields.get(label)?
                        } else if shape.ordered.len() > 1 {
                            let Data::Tuple(fields) = p.as_ref() else {
                                return None;
                            };
                            fields.get(i)?
                        } else {
                            p.as_ref()
                        };
                        let pattern = Term::read(self, &shape.types[label]).ok()?;
                        let value =
                            self.represented_type(field, site, budget.descend()?, Some(&pattern))?;
                        if !pattern.constrain(&value, &mut vars) {
                            return None;
                        }
                    }
                    for (key, i) in shape.variables() {
                        if let Some(t) = vars.remove(key) {
                            args[i] = t;
                        }
                    }
                }
                Term::of(C::Enum(key.owner), args)
            }
            Data::Sequence(_)
                if child(C::List, 0).is_some_and(|t| t.head == Head::Known(C::Top)) =>
            {
                Term::of(C::List, vec![Term::known(C::Top)])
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
                    Some(x) => {
                        self.represented_type(x, site, budget.descend()?, child(C::List, 0))?
                    }
                    None => Term::hole(),
                }],
            ),
            Data::Columns(_) | Data::Packed(_) => Term::of(C::List, vec![Term::hole()]),
            Data::Never(_) | Data::Inferred(_, None) => Term::hole(),
            _ => scalar(value.upper_tag()?),
        })
    }

    // MixedArguments.specialize. Keep the order of a first-order
    // application after alias expansion. Its open slots are bare parent
    // parameters or holes, and every other argument is closed.
    pub(in super::super) fn mixed_structure(&self, ty: &Node) -> Option<Term> {
        let inner = match ty.first_child()?.kind() {
            K::ParenthesizedTypeGroup | K::BracketRow => product::transparent_type_group(ty, true),
            K::TypePathTail | K::TypeApplyArgument => None,
            _ => return None,
        };
        let ty = inner.as_ref().unwrap_or(ty);
        if arguments(ty).nth(1).is_none() && self.attached.aliases.applied_at(ty).is_none() {
            return None;
        }
        // The caller owns a leading result row. A term cannot represent
        // a nested row or an arrow, including an arrow in an argument.
        let mut parts = ty.children().peekable();
        parts.next_if(|n| n.kind() == K::BracketRow);
        if parts.any(|part| {
            part.descendants()
                .any(|n| matches!(n.kind(), K::TypeArrowTail | K::BracketRow))
        }) {
            return None;
        }
        let term = Term::read(self, ty).ok()?;
        let Head::Known(Constructor::Structure(key)) = term.head else {
            return None;
        };
        let layout = self.attached.layout_by_id(key)?.1;
        if layout.arity != term.args.len() || layout.fields.is_none() || layout.nested() {
            return None;
        }
        let mut fixed = false;
        let mut open = false;
        for arg in &term.args {
            if arg.concrete() {
                fixed = true;
            } else if arg.args.is_empty() {
                open = true;
            } else {
                return None;
            }
        }
        (fixed && open).then_some(term)
    }

    // A local ascription has holes but no enclosing signature binders.
    // Leave named variables in a local alias to its own substitution.
    pub(in super::super) fn mixed_annotation(&self, ty: &Node, scoped: bool) -> Option<Term> {
        self.mixed_structure(ty).filter(|term| {
            scoped
                || !term
                    .args
                    .iter()
                    .any(|arg| matches!(arg.head, Head::Param(_)))
        })
    }

    // Shared by inference and the check on concrete storage. Retain the
    // complete term, including any further applications inside its fields.
    pub(in super::super) fn applied_record_term(
        &self,
        ty: &Node,
    ) -> Option<(Term, &attached::Layout)> {
        if ty.first_child().is_none() && self.attached.aliases.applied_at(ty).is_none() {
            return None;
        }
        let term = Term::read(self, ty).ok()?;
        let Head::Known(Constructor::Structure(key)) = term.head else {
            return None;
        };
        if term.args.is_empty() || !term.concrete() {
            return None;
        }
        Some((term, self.attached.layout_by_id(key)?.1))
    }

    pub(in super::super) fn check_application(
        &self,
        arg: &Data,
        ty: &Node,
        site: &Node,
        vars: &mut Vars,
    ) -> Check<()> {
        let written = Term::read(self, ty)?;
        self.check_term(arg, ty, site, vars, &written)
    }

    pub(in super::super) fn check_term(
        &self,
        arg: &Data,
        ty: &Node,
        site: &Node,
        vars: &mut Vars,
        written: &Term,
    ) -> Check<()> {
        // Check every possible tag, including alternatives that provide
        // no value for a parameter. This inspects recipes only.
        let mut left = 4096;
        let mut check = |arm: &Data| {
            let actual = self
                .represented_type(arm, site, Budget::new(&mut left), Some(written))
                .ok_or_else(|| unsupported(ty))?;
            if !written.constrain(&actual, vars) {
                return Err(mismatch(site));
            }
            Ok(())
        };
        if let Data::Variant(slot, _) = arg
            && self.stored_tree_owner(*slot).is_none()
        {
            self.choice_samples(arg, site)?.iter().try_for_each(check)
        } else {
            check(arg)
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

    /// Whether the components of a product share no variables, so each
    /// component can check its own annotation.
    fn plain_group(&self, d: &Driver<'_>, ty: &Node) -> bool {
        // A list of plain products also needs the component checker:
        // it supplies the column layout even for an empty literal.
        (tokens(ty).next().is_none()
            && (one(ty, K::ParenthesizedTypeGroup).is_ok() || one(ty, K::NamedRecordType).is_ok())
            || d.structural_list_annotation(ty))
            && ty.descendants().all(|part| {
                part.kind() != K::TypeExpression
                    || !tokens(&part).any(|t| t.kind() == K::SigilIdentifier)
                        && d.attached
                            .aliases
                            .applied_at(&part)
                            .is_none_or(|alias| alias.params.is_empty())
            })
    }

    // Mixed first-order slots share the signature's own binders. A
    // second constructor match would demand equality before widening.
    pub(in super::super) fn constructor_header(&self, d: &Driver<'_>, ty: &Node) -> bool {
        self.annotation(d, ty) && d.mixed_structure(ty).is_none()
    }

    pub(in super::super) fn annotation(&self, d: &Driver<'_>, ty: &Node) -> bool {
        if !self.active || d.attached.aliases.plain_at(ty).is_some() || self.plain_group(d, ty) {
            return false;
        }
        // Closed aliases inside ref and represented sequence structures
        // belong to their ordinary annotation checkers. A kinded value
        // term cannot retain an effect row or invariant sequence layout.
        let alias = self.contains_alias(d, ty);
        if alias && d.closed_sequence_structure(ty) {
            return false;
        }
        applied(ty)
            || alias && d.reference_annotation(ty).is_none()
            || !self.higher.is_empty()
                && arguments(ty).next().is_some()
                && Constructor::at(d, ty).is_some_and(|owner| self.higher.contains_key(&owner))
    }
}
