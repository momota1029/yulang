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
    facts: &mut graph::ReceiverFacts<'_>,
    reads: &mut Vec<(Id, Id)>,
) -> Option<bool> {
    let solved = facts.graph();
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
        } else if solved.has_product(source) {
            #[cfg(test)]
            inputs::record(g, solved, source, row);
            g.connect_record_read(solved, source, row);
        } else if !methods(d, g, facts, source, row)? {
            later.push((source, row));
        }
    }
    *reads = later;
    Some(true)
}

// CompanionInputs.exact_iff. A delayed field read has an empty
// immediate row. Applying the receiver must be pure. The result keeps
// its full type, including effects of any following applications.
fn methods(
    d: &Driver<'_>,
    g: &mut Graph,
    facts: &mut graph::ReceiverFacts<'_>,
    source: Id,
    row: Id,
) -> Option<bool> {
    let reference = facts.graph().is_reference(source);
    let interface = d
        .interfaces
        .as_ref()
        .and_then(|all| facts.companion(source, all));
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
        let method = scheme.receiver_target(g);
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
            if !probe.solve_stored()? || !resolve(d, self, &mut probe.receiver_facts(), &mut reads)?
            {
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

    pub(super) fn read_name(&self, g: &Graph, schedule: &Schedule) -> Option<&str> {
        let Field::Name(name) = &self.key else {
            return None;
        };
        if self.index.is_some()
            || g.field_writes.contains(&self.result)
            || schedule.frozen.contains_key(&self.site)
            || g.has_product(self.value)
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

pub(super) enum Projection<'a> {
    Named(Declared<'a>),
    Index(Option<(&'a Arc<attached::Signature>, &'a attached::Contract)>),
}

impl Projection<'_> {
    pub(super) fn connect(self, d: &Driver<'_>, g: &mut Graph, dot: &Dot) -> Option<()> {
        match self {
            Self::Named(field) => field.connect(d, g, dot, false),
            Self::Index(signature) => dot.select_keyed(g, signature, &d.attached),
        }
    }
}

// RoleAtUse.declared_fields. Alignment cannot replace an existing
// owner. ReceiverSupport also rules out a competing index field on a
// still open receiver or a list. Choose every site before connecting any.
pub(super) fn wave<'a>(
    d: &'a Driver<'_>,
    g: &Graph,
    dots: &[Dot],
    schedule: &Schedule,
    cut: &graph::ReceiverCut,
) -> Option<smallvec::SmallVec<[Projection<'a>; 4]>> {
    let mut fields = smallvec::SmallVec::new();
    let mut support = None;
    for dot in dots {
        if dot.index.is_none() {
            fields.push(Projection::Named(dot.declared(d, g, schedule)?));
            continue;
        }
        if !d.casts.is_empty()
            || g.field_writes.contains(&dot.result)
            || schedule.frozen.contains_key(&dot.site)
        {
            return None;
        }
        let signature = d.attached.explicit_index(&dot.node);
        if signature.is_some_and(|(_, c)| c.wrapper.is_some()) {
            return None;
        }
        if support.is_none() {
            support = Some(g.receiver_support(cut)?);
        }
        support.as_ref()?.collection(dot.value)?;
        fields.push(Projection::Index(signature));
    }
    Some(fields)
}

// RoleAtUse.field_worklist. Index the consumers of each missing
// receiver once. A new declaration wakes only its own readers. Keep
// the original order within each wave, including for sibling fields.
// Nothing is published until the complete graph passes its final solve.
pub(super) fn through_inputs(
    d: &Driver<'_>,
    g: &mut Graph,
    dots: &[Dot],
    schedule: &Schedule,
) -> Option<()> {
    let mut inputs = g.field_inputs()?;
    let mut waiting = graph::PortMap::<smallvec::SmallVec<[usize; 1]>>::default();
    let mut ready = smallvec::SmallVec::<[usize; 4]>::new();
    for (i, dot) in dots.iter().enumerate() {
        let name = dot.read_name(g, schedule)?;
        if receivers::possible(d, &dot.node, name) {
            return None;
        }
        if g.field_producer(&inputs, dot.value).is_some() {
            ready.push(i);
        } else if inputs.vacant(dot.value) {
            waiting.entry(dot.value).or_default().push(i);
        } else {
            return None;
        }
    }
    let chained = !waiting.is_empty();
    if ready.is_empty()
        || (chained
            && dots
                .iter()
                .filter(|dot| waiting.contains_key(&dot.result))
                .count()
                != waiting.len())
    {
        return None;
    }

    // Avoid copying a graph on the common path where the first
    // receiver has a method rather than a declared field.
    let mut candidate: Option<Graph> = None;
    let mut selected = smallvec::SmallVec::<[(usize, Nominal); 4]>::new();
    let mut fields = smallvec::SmallVec::<[Declared<'_>; 4]>::new();
    let mut next = smallvec::SmallVec::<[usize; 4]>::new();
    #[cfg(test)]
    let mut agreed = true;
    loop {
        let current = candidate.as_mut().unwrap_or(&mut *g);
        #[cfg(test)]
        let probe = {
            let mut probe = current.probe();
            agreed &= probe.solve() == Some(true);
            probe
        };
        for &i in &ready {
            let dot = &dots[i];
            let source = current.field_producer(&inputs, dot.value)?;
            let name = dot.read_name(current, schedule)?;
            let field = Declared::at(
                d,
                current,
                source,
                |owner| d.bundled.visible(owner, &dot.node),
                name,
            )?;
            if let Some(readers) = waiting.remove(&dot.result) {
                // A polymorphic or callable producer can open a new
                // parameter or install a deferred application. It needs
                // the ordinary receiver probe before further selections.
                if !matches!(&field, Declared::Typed(_, layout, _) if layout.arity == 0 && !layout.arrows)
                {
                    return None;
                }
                next.extend(readers);
            }
            let owner = current.declared_head(source)?.owner;
            #[cfg(test)]
            {
                agreed &= current.declared_owner(source) == probe.declared_owner(dot.value)
                    && probe.declared_head(dot.value).map(|h| h.owner) == Some(owner);
            }
            selected.push((i, owner));
            fields.push(field);
        }
        let target = candidate.get_or_insert_with(|| g.snapshot());
        for (i, field) in ready.drain(..).zip(fields.drain(..)) {
            field.connect(d, target, &dots[i], false)?;
        }
        if next.is_empty() {
            break;
        }
        inputs.extend(target)?;
        next.sort_unstable();
        std::mem::swap(&mut ready, &mut next);
    }
    let mut candidate = candidate?;
    // Field declarations can add sequence ports. Dense arithmetic
    // runs only at solve time, so check for it once more here instead
    // of scanning the entire container table at every step.
    if !waiting.is_empty()
        || (chained && candidate.has_dense_operations())
        || !finish_graph(&mut candidate, &[])?
    {
        return None;
    }
    for &(i, owner) in &selected {
        if candidate.declared_head(dots[i].value)?.owner != owner {
            return None;
        }
    }
    #[cfg(test)]
    {
        assert!(agreed);
        roles::tests::VIA_INPUT.update(|count| count + dots.len());
    }
    *g = candidate;
    Some(())
}
