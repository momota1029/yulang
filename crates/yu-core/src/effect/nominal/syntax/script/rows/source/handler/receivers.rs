//! §6.4. A receiver of several types selects a method by the only type
//! that has it. The other members enter that type by conversion (§6.5).
use super::*;

pub(super) enum Choice {
    /// The ordinary selection applies.
    Keep,
    /// Another selection of this wave can still add a member.
    Wait,
    One(String),
    Ambiguous(Vec<String>),
}

/// What the receivers of one wave can be decided from.
pub(super) struct Wave {
    open: std::collections::HashSet<Id>,
    unsettled: std::collections::HashSet<Id>,
}

impl Wave {
    /// None if no receiver of the wave could enter another type.
    pub(super) fn new<'a>(
        d: &Driver<'_>,
        g: &Graph,
        solved: &Graph,
        dots: &[Dot],
        results: impl Iterator<Item = Id> + 'a,
    ) -> Option<Self> {
        if !dots
            .iter()
            .any(|dot| matches!(&dot.key, Field::Name(name) if possible(d, &dot.node, name)))
        {
            return None;
        }
        let mut open = solved.open_sources();
        open.extend(g.quotients());
        Some(Self {
            open,
            unsettled: g.reached(dots.iter().map(|dot| dot.result).chain(results)),
        })
    }

    pub(super) fn select(
        &self,
        d: &Driver<'_>,
        g: &Graph,
        solved: &Graph,
        dot: &Dot,
        settled: bool,
    ) -> Choice {
        let Field::Name(name) = &dot.key else {
            return Choice::Keep;
        };
        if dot.index.is_some()
            || g.field_writes.contains(&dot.result)
            || !possible(d, &dot.node, name)
        {
            return Choice::Keep;
        }
        if !settled && solved.has_open_source(dot.value, &self.unsettled) {
            return Choice::Wait;
        }
        let Some(types) = solved.receiver_types(dot.value, &self.open) else {
            return Choice::Keep;
        };
        let (mut owners, others): (Vec<_>, Vec<_>) = types
            .into_iter()
            .partition(|ty| owns(d, ty, name, Some(&dot.node)));
        let module = d.casts.module(&dot.node);
        match owners.len() {
            0 => Choice::Keep,
            // The missing Display is the better report without a conversion.
            1 if printed(d, name)
                && !others
                    .iter()
                    .all(|x| d.casts.get(module, x, &owners[0]).is_some()) =>
            {
                Choice::Keep
            }
            1 => Choice::One(owners.remove(0)),
            // Display observes the tag of each member by itself.
            _ if printed(d, name) => Choice::Keep,
            _ => Choice::Ambiguous(owners),
        }
    }
}

/// Some conversion enters a type with a member of this name. Without one
/// a receiver of several types keeps the ordinary selection.
pub(super) fn possible(d: &Driver<'_>, site: &Node, name: &str) -> bool {
    !d.casts.is_empty()
        && !d.effects.catalog.has_method_at(name, site)
        && !matches!(name, "get" | "run" | "update" | "throw")
        && (printed(d, name) || d.open_method(name, site).is_none())
        && d.fold_default(name).is_none()
        && !d.attached.fold_method(name)
        && !d.attached.index_method(name)
        && d.casts
            .targets(d.casts.module(site))
            .any(|to| owns(d, to, name, None))
}

pub(super) fn ambiguous(d: &Driver<'_>, dot: &Dot, types: &[String]) -> Diagnostic {
    let Field::Name(name) = &dot.key else {
        unreachable!()
    };
    let mut issue = error(&dot.node, Cause::Ambiguous(name.clone()));
    issue.shape = Some(Box::new(ShapeMismatch {
        actual: types.join(" | "),
        required: format!("one type with the member {name}"),
        related: None,
    }));
    d.locate(&dot.node, issue)
}

/// Ports that demand and supply a value of the named type.
pub(super) fn boundary(d: &Driver<'_>, g: &mut Graph, name: &str) -> Option<(Id, Id)> {
    if let Some(atom) = Base::from_name(name) {
        let (demand, supply) = (g.port(), g.port());
        g.require(demand, Bound::scalar(atom));
        g.supply(supply, Bound::scalar(atom));
        return Some((demand, supply));
    }
    let id = d.attached.layouts.get(name)?.id;
    Some((
        products::nominal(d, g, id, false)?,
        products::nominal(d, g, id, true)?,
    ))
}

fn printed(d: &Driver<'_>, name: &str) -> bool {
    name == "say" || formatting_role(d, name).is_some()
}

// A member that is private at `site` is no candidate.
fn owns(d: &Driver<'_>, ty: &str, name: &str, site: Option<&Node>) -> bool {
    let scalar = Base::from_name(ty);
    let field = d
        .shapes
        .get(ty)
        .is_some_and(|s| !s.positional && s.ordered.iter().any(|(key, _)| key == name));
    if field && site.is_none_or(|n| d.bundled.visible(ty, n)) {
        return true;
    }
    if d.methods
        .get(ty, name)
        .is_some_and(|f| site.is_none_or(|n| f.visible_at(n)))
    {
        return true;
    }
    let path = if scalar == Some(Base::Str) {
        text::STRINGS
    } else {
        ty
    };
    if let Some(all) = d.interfaces.as_ref()
        && all.has_method(name)
        && all
            .get(path)
            .is_some_and(|ts| ts.methods.contains_key(name))
    {
        return true;
    }
    if printed(d, name) {
        return scalar.is_some()
            || if name == "debug" {
                let layout = d.attached.layouts.get(ty);
                layout.is_some_and(|l| l.debug.is_some())
            } else {
                d.attached.display_for(ty).is_some()
            };
    }
    if let Some(op) = d.attached.arithmetic(name) {
        return match scalar {
            Some(Base::Int | Base::Rat | Base::Float) => true,
            Some(Base::Str) => matches!(op, Arithmetic::Add | Arithmetic::Eq),
            Some(Base::Bool) => op == Arithmetic::Eq,
            None => {
                op == Arithmetic::Eq
                    && (d.attached.equalities.contains_key(ty)
                        || d.attached
                            .layouts
                            .get(ty)
                            .is_some_and(|l| l.equality_fields().is_some()))
            }
        };
    }
    let Some((role, _)) = d.attached.signature(name) else {
        return false;
    };
    let key = match scalar {
        Some(base) => attached::ReceiverKey::Scalar(base),
        None => match d.attached.layouts.get(ty) {
            Some(layout) => attached::ReceiverKey::Nominal(layout.id, ty.into()),
            None => return false,
        },
    };
    !matches!(role.unary_instance(&key), Err(attached::Selection::Missing))
}
