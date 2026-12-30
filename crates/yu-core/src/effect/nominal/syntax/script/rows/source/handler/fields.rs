//! Keep projection choice separate from applying its constraints.
//! A probe may supply a previously unknown head. Its private ports are
//! never referenced by the live graph.
use super::*;
#[cfg(test)]
mod inputs;

pub(super) enum Declared<'a> {
    Typed(&'a str, &'a Arc<attached::Layout>, &'a Node),
    Column(Head, attached::Column),
}

impl<'a> Declared<'a> {
    pub(super) fn read(d: &'a Driver<'_>, solved: &Graph, dot: &Dot, name: &str) -> Option<Self> {
        Self::at(
            d,
            solved,
            dot.value,
            |owner| d.bundled.visible(owner, &dot.node),
            name,
        )
    }

    fn at(
        d: &'a Driver<'_>,
        solved: &Graph,
        value: Id,
        visible: impl Fn(&str) -> bool,
        name: &str,
    ) -> Option<Self> {
        if let Some(owner) = solved.declared_owner(value)
            && let Some((owner, layout)) = d.attached.layouts.get_key_value(owner)
            && !layout.positional
            && (layout.arity == 0 || layout.nested())
            && (layout.fields.is_none() || text::opaque(owner.as_str()).is_some())
            && visible(owner)
            && let Some(ty) = d.shapes.get(owner).and_then(|shape| shape.types.get(name))
        {
            return Some(Self::Typed(owner, layout, ty));
        }
        if let Some((head, column)) = solved.declared_field(value, name)
            && (!matches!(head.owner, Nominal::Opaque(_)) || d.bundled.has_structure(&head.name))
            && visible(&head.name)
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
        self.project(d, g, dot.value, dot.result, Some(dot), write)
    }

    fn project(
        self,
        d: &Driver<'_>,
        g: &mut Graph,
        value: Id,
        result: Id,
        local: Option<&Dot>,
        write: bool,
    ) -> Option<()> {
        match self {
            Self::Typed(owner, layout, ty) => {
                let field = if layout.arity == 0 && !layout.arrows {
                    let receiver = products::nominal(d, g, layout.id, false)?;
                    g.flow(value, receiver);
                    if write {
                        let target = products::closed_field(d, g, ty, false)?;
                        g.flow(result, target);
                    }
                    products::closed_field(d, g, ty, true)?
                } else {
                    let write_target = write.then_some(result);
                    data_fields::project(d, g, value, owner, layout, ty, write_target)?
                };
                let Some(dot) = local else {
                    g.flow(field, result);
                    return Some(());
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
                let Some(dot) = local else {
                    return g.project_field(value, head, column, result);
                };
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

// FieldInputs.instantiate. Use the lexical site at which a field was
// read, and the receiver at this particular application. The original
// read already accounted for its immediate effects. Keep unresolved
// receivers until another selection can no longer supply a declaration.
pub(super) fn resolve(
    d: &Driver<'_>,
    g: &mut Graph,
    solved: &Graph,
    reads: &mut Vec<(Id, Id)>,
) -> Option<bool> {
    let mut later = Vec::new();
    for (source, row) in reads.drain(..) {
        if let Some(owner) = solved.declared_owner(source) {
            g.record_read_result(source, row, source);
            let sites = g.field_reads[&row].clone();
            for (key, site) in sites.iter() {
                let Field::Name(name) = key else { return None };
                let visible = d.bundled.public_layout(owner) || site.permits(owner);
                let field = Declared::at(d, solved, source, |_| visible, name);
                #[cfg(test)]
                inputs::nominal(d, owner, site, name, field.is_some());
                let Some(field) = field else {
                    // No accessible declaration satisfies this request.
                    // Feed the failed field demand to ordinary width
                    // checking so the diagnostic retains both shapes.
                    g.flow(source, row);
                    break;
                };
                let result = *g.products[&row].get(key)?;
                field.project(d, g, source, result, None, false)?;
            }
        } else if solved.products.contains_key(&source) {
            #[cfg(test)]
            inputs::record(g, solved, source, row);
            g.connect_record_read(solved, source, row);
        } else if !methods(d, g, solved, source, row)? {
            later.push((source, row));
        }
    }
    *reads = later;
    Some(true)
}

// CompanionInputs.exact_iff. A delayed field read has an empty
// immediate row. Applying the receiver must be pure. The result keeps
// its full type, including effects of any following applications.
fn methods(d: &Driver<'_>, g: &mut Graph, solved: &Graph, source: Id, row: Id) -> Option<bool> {
    let reference = solved.is_reference(source);
    let interface = d
        .interfaces
        .as_ref()
        .and_then(|all| solved.companion(source, all));
    if !reference && interface.is_none() {
        return Some(false);
    }
    let sites = g.field_reads[&row].clone();
    for key in sites.keys() {
        let Field::Name(name) = key else { return None };
        let result = *g.products[&row].get(key)?;
        if reference && let Some((_, method)) = g.reference_method(source, name) {
            // One syntax site can also be used with a record. Leave the
            // selection for lowering to this particular application.
            g.flow(method, result);
            continue;
        }
        let scheme = interface
            .and_then(|entry| entry.methods.get(name))
            .and_then(Option::as_deref);
        let pure = scheme.filter(|s| {
            matches!(&s.ty, Ty::Arrow(_, row, _) if row.result.is_empty() && row.families.is_empty())
        });
        #[cfg(test)]
        inputs::companion(scheme, pure.is_some());
        let Some(scheme) = pure else {
            // The receiver is known and cannot meet this field demand.
            g.flow(source, row);
            break;
        };
        let method = scheme.instantiate(g);
        let now = g.row();
        g.apply_method(method, source, result, now);
    }
    Some(true)
}

impl Graph {
    // Captures from different components meet only at the stored
    // binding. Resolve their field sites using the same declarations
    // as ordinary calls, including nested nominal fields.
    pub(in super::super::super) fn solve_captured(&mut self, d: &Driver<'_>) -> Option<bool> {
        let mut reads = std::mem::take(&mut self.pending_reads);
        while !reads.is_empty() {
            let before = reads.len();
            let mut probe = self.probe();
            if !probe.solve_stored()? || !resolve(d, self, &probe, &mut reads)? {
                return Some(false);
            }
            if reads.len() == before {
                self.pending_reads = reads;
                break;
            }
        }
        self.solve_stored()
    }
}

impl Dot {
    fn declared<'a>(
        &self,
        d: &'a Driver<'_>,
        g: &Graph,
        schedule: &Schedule,
    ) -> Option<Declared<'a>> {
        Declared::read(d, g, self, self.read_name(g, schedule)?)
    }

    fn read_name(&self, g: &Graph, schedule: &Schedule) -> Option<&str> {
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
        Some(name)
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

// Plan the whole wave before connecting any field. Use an independent
// snapshot for the ordinary final solve. If any constraint fails, let
// the original probe choose the first diagnostic.
pub(super) fn through_inputs(
    d: &Driver<'_>,
    g: &mut Graph,
    dots: &[Dot],
    schedule: &Schedule,
) -> Option<()> {
    let inputs = g.field_inputs()?;
    let mut fields = smallvec::SmallVec::<[Declared<'_>; 4]>::new();
    for dot in dots {
        let name = dot.read_name(g, schedule)?;
        if receivers::possible(d, &dot.node, name) {
            return None;
        }
        let source = g.field_producer(&inputs, dot.value)?;
        fields.push(Declared::at(
            d,
            g,
            source,
            |owner| d.bundled.visible(owner, &dot.node),
            name,
        )?);
    }
    let mut candidate = g.snapshot();
    for (dot, field) in dots.iter().zip(fields) {
        field.connect(d, &mut candidate, dot, false)?;
    }
    if !finish_graph(&mut candidate, &[])? {
        return None;
    }
    for dot in dots {
        let source = g.field_producer(&inputs, dot.value)?;
        if candidate.declared_owner(dot.value) != g.declared_owner(source) {
            return None;
        }
    }
    #[cfg(test)]
    {
        roles::tests::VIA_INPUT.update(|count| count + dots.len());
        let mut probe = g.probe();
        assert_eq!(probe.solve(), Some(true));
        for dot in dots {
            let source = g.field_producer(&inputs, dot.value).unwrap();
            assert_eq!(g.declared_owner(source), probe.declared_owner(dot.value));
        }
    }
    *g = candidate;
    Some(())
}
