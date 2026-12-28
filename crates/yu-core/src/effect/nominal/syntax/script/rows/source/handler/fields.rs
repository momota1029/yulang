//! Keep projection choice separate from applying its constraints.
//! A probe may supply a previously unknown head. Its private ports are
//! never referenced by the live graph.
use super::*;

pub(super) enum Declared<'a> {
    Typed(&'a str, &'a Arc<attached::Layout>, &'a Node),
    Column(Head, attached::Column),
}

impl<'a> Declared<'a> {
    pub(super) fn read(d: &'a Driver<'_>, solved: &Graph, dot: &Dot, name: &str) -> Option<Self> {
        if let Some(owner) = solved.declared_owner(dot.value)
            && let Some((owner, layout)) = d.attached.layouts.get_key_value(owner)
            && !layout.positional
            && (layout.arity == 0 || layout.nested())
            && (layout.fields.is_none() || text::opaque(owner.as_str()).is_some())
            && d.bundled.visible(owner, &dot.node)
            && let Some(ty) = d.shapes.get(owner).and_then(|shape| shape.types.get(name))
        {
            return Some(Self::Typed(owner, layout, ty));
        }
        if let Some((head, column)) = solved.declared_field(dot.value, name)
            && (!matches!(head.owner, Nominal::Opaque(_)) || d.bundled.has_structure(&head.name))
            && d.bundled.visible(&head.name, &dot.node)
        {
            return Some(Self::Column(head, column));
        }
        None
    }

    pub(super) fn connect(
        self,
        d: &Driver<'_>,
        g: &mut Graph,
        dot: &Dot,
        write: bool,
    ) -> Option<()> {
        match self {
            Self::Typed(owner, layout, ty) => {
                let field = if layout.arity == 0 && !layout.arrows {
                    let receiver = products::nominal(d, g, layout.id, false)?;
                    g.flow(dot.value, receiver);
                    if write {
                        let target = products::closed_field(d, g, ty, false)?;
                        g.flow(dot.result, target);
                    }
                    products::closed_field(d, g, ty, true)?
                } else {
                    let write_target = write.then_some(dot.result);
                    data_fields::project(d, g, dot.value, owner, layout, ty, write_target)?
                };
                if !write {
                    if d.shapes.get(owner)?.quantified(ty) {
                        if let Some(uses) = g.field_uses.remove(&dot.result) {
                            for target in uses.reads {
                                let opened =
                                    data_fields::project(d, g, dot.value, owner, layout, ty, None)?;
                                g.flow(opened, target);
                            }
                        }
                    } else {
                        dot.share_field_uses(g);
                    }
                }
                g.select_method(dot.result, field);
                g.flow(field, dot.result);
                g.include(dot.action, dot.now);
            }
            Self::Column(head, column) => {
                if let Some((index, row)) = dot.index {
                    let field = g.port();
                    g.project_field(dot.value, head, column, field)?;
                    let value = g.call(field, index, row, dot.now);
                    g.flow(value, dot.result);
                } else {
                    g.project_field(dot.value, head, column, dot.result)?;
                    if !write {
                        dot.share_field_uses(g);
                    }
                    g.include(dot.action, dot.now);
                }
            }
        }
        Some(())
    }
}

impl Dot {
    fn declared<'a>(
        &self,
        d: &'a Driver<'_>,
        g: &Graph,
        schedule: &Schedule,
    ) -> Option<Declared<'a>> {
        let Field::Name(name) = &self.key else {
            return None;
        };
        if self.index.is_some()
            || g.field_writes.contains(&self.result)
            || schedule.frozen.contains_key(&self.site)
            || g.products.contains_key(&self.value)
            || g.is_reference(self.value)
        {
            return None;
        }
        Declared::read(d, g, self, name)
    }

    // A closed stored field already carries its declared type. Use
    // exactly the same lookup as the ordinary projection wave.
    pub(in super::super) fn capture_type<'a>(
        &self,
        d: &'a Driver<'_>,
        g: &Graph,
        schedule: &Schedule,
    ) -> Option<&'a Node> {
        let Declared::Typed(_, layout, ty) = self.declared(d, g, schedule)? else {
            return None;
        };
        (layout.arity == 0 && !layout.arrows).then_some(ty)
    }
}

// RoleAtUse.declared_fields. Alignment can add nominal heads, but
// cannot replace an existing one in a successful solve. Only decide
// a complete wave, before changing any of the graph's edges.
pub(super) fn wave<'a>(
    d: &'a Driver<'_>,
    g: &Graph,
    dots: &[Dot],
    schedule: &Schedule,
) -> Option<smallvec::SmallVec<[Declared<'a>; 4]>> {
    let mut fields = smallvec::SmallVec::new();
    for dot in dots {
        fields.push(dot.declared(d, g, schedule)?);
    }
    Some(fields)
}
