//! §6.5. LiteralCasts.finish. Ask the consumer for the invariant element
//! type before attaching the original elements to their common center.
use super::*;
use kinds::{Constructor as C, Head as TypeHead, Term};

#[derive(Clone)]
struct Element {
    value: Id,
    center: Id,
    site: Node,
    module: Module,
}

#[derive(Default, Clone)]
pub(super) struct Constructions {
    parameters: HashSet<Id>,
    fields: HashMap<Id, Product<(Id, Node)>>,
    pending: Vec<Element>,
    plans: Vec<(Node, Rc<Term>)>,
}

impl Graph {
    pub(in super::super::super) fn constructor_parameters(&mut self, owner: usize, slots: &[Id]) {
        if let Some(casts) = &mut self.casts
            && !casts.enums.contains(&owner)
        {
            casts.construction.parameters.extend(slots);
        }
    }

    pub(in super::super::super) fn invariant_parameters(
        &mut self,
        slots: impl Iterator<Item = Id>,
    ) {
        if let Some(casts) = &mut self.casts {
            casts.construction.parameters.extend(slots);
        }
    }

    pub(in super::super::super) fn invariant_input(&self, input: Id) -> bool {
        self.casts
            .as_ref()
            .is_some_and(|casts| casts.construction.parameters.contains(&input))
    }

    pub(in super::super::super) fn construction_fields(
        &mut self,
        value: Id,
        sites: Product<(Id, Node)>,
    ) {
        if !sites.is_empty()
            && let Some(casts) = &mut self.casts
        {
            casts.construction.fields.insert(value, sites);
        }
    }

    pub(in super::super::super) fn constructor_record(&mut self, value: Id, input: Id) -> Id {
        let Some(casts) = &self.casts else {
            return value;
        };
        let Some(sites) = casts.construction.fields.get(&value) else {
            return value;
        };
        let Some(targets) = self.products.get(&input) else {
            return value;
        };
        let Some(fields) = self.products.get(&value) else {
            return value;
        };
        let pending = sites
            .iter()
            .filter_map(|(k, (source, site))| {
                let &center = targets.get(k)?;
                // A spread may have supplied the field before the explicit
                // entry. Only the chosen expression owns this boundary.
                if fields.get(k) != Some(source) || !self.invariant_input(center) {
                    return None;
                }
                Some((k.clone(), *source, center, site.clone()))
            })
            .collect::<Vec<_>>();
        if pending.is_empty() {
            return value;
        }
        let mut adjusted = (**fields).clone();
        for (k, source, center, site) in pending {
            self.construction_element(source, center, &site);
            adjusted.insert(k, center);
        }
        let record = self.port();
        self.product(record, adjusted, true);
        record
    }

    pub(in super::super::super) fn constructor_argument(
        &mut self,
        f: CallTarget,
        value: Id,
        site: &Node,
    ) -> Id {
        if self.casts.is_none() {
            return value;
        }
        let Some(arg) = f.arrow(self) else {
            return value;
        };
        if self.invariant_input(arg.input) {
            self.construction_element(value, arg.input, site);
            return arg.input;
        }
        self.constructor_record(value, arg.input)
    }

    pub(in super::super::super) fn construction_element(
        &mut self,
        value: Id,
        center: Id,
        site: &Node,
    ) {
        // Preserve structural links to nested literals if the enclosing
        // value cannot itself start a conversion.
        let Some(casts) = &self.casts else {
            self.flow(value, center);
            return;
        };
        let head = self.construction_head(value);
        if head.is_none_or(|h| casts.rules.starts_at(casts.module, h)) {
            let casts = self.casts.as_mut().unwrap();
            casts.construction.pending.push(Element {
                value,
                center,
                site: site.clone(),
                module: casts.module,
            });
        } else {
            self.flow(value, center);
        }
    }

    fn construction_head(&self, value: Id) -> Option<C> {
        if self.lists.contains_key(&value) {
            Some(C::List)
        } else if let Some(fields) = self.products.get(&value) {
            Some(C::Tuple(fields.len()))
        } else if let Some((h, _)) = self.variants.get(&value) {
            match h.owner {
                Nominal::Enum(i) | Nominal::MultiEnum(i) => Some(C::Enum(i)),
                Nominal::Projected(i) | Nominal::Struct { id: i, .. } => Some(C::Structure(i)),
                _ => None,
            }
        } else {
            None
        }
    }

    // A rule may start at the enclosing type and end somewhere else.
    // Preserve the consumer's path into nested constructions when both
    // sides have the same head. A different head still requires a cast
    // of the whole value. Never commit these provisional edges.
    fn align_constructions(&mut self, parts: &[Element]) {
        if parts.len() < 2 {
            return;
        }
        let mut pending = parts
            .iter()
            .filter_map(|p| {
                let head = self.construction_head(p.value)?;
                // A closed record has no inner argument to determine. It
                // can still participate in an ordinary whole-value cast.
                if matches!(head, C::Structure(_))
                    && self
                        .variants
                        .get(&p.value)?
                        .0
                        .layout
                        .as_ref()
                        .is_some_and(|l| l.arity == 0)
                {
                    return None;
                }
                Some((head, p.value, p.center))
            })
            .collect::<smallvec::SmallVec<[_; 4]>>();
        while !pending.is_empty() {
            let mut aligned = None;
            pending.retain(|&mut (head, value, center)| {
                let Some(target) = self.construction_head(center) else {
                    return true;
                };
                if head == target && self.cast_term(value, None).is_none() {
                    aligned
                        .get_or_insert_with(|| self.probe())
                        .flow(value, center);
                }
                false
            });
            let Some(mut next) = aligned else { return };
            if next.solve_constraints(None) != Some(true) {
                return;
            }
            *self = next;
        }
    }

    pub(super) fn original_elements(&mut self) {
        let parts = std::mem::take(&mut self.casts.as_mut().unwrap().construction.pending);
        for part in parts {
            self.flow(part.value, part.center);
        }
    }

    // A conflicting later constraint cannot decide the storage of an
    // earlier binding. Only consult a successful prefix, and let the
    // ordinary source check report the failure at the original use.
    fn later_constraints(
        &mut self,
        d: &Driver<'_>,
        uses: source::ConstructionUses<'_>,
    ) -> Option<Self> {
        let link = d.link?;
        let users = link.construction_users(uses.position);
        if users.is_empty() {
            return None;
        }
        link.without_test_reads(|| {
            let mut preview = |end| {
                // A cell's initializer participates in its uses. Keep
                // its operators so e.g. a division can supply an element.
                let mut graph = if self.inferred_cell.is_some() {
                    let mut graph = self.snapshot();
                    graph.probing = true;
                    graph.cell_role_inputs = Some(Box::default());
                    graph
                } else {
                    self.probe()
                };
                let valid = graph.preview_uses(d, uses, users[..end].iter().copied());
                (valid == Some(true)).then_some(graph)
            };
            if let Some(solved) = preview(users.len()) {
                return Some(solved);
            }
            let (mut lo, mut hi) = (0, users.len());
            let mut best = None;
            while lo + 1 < hi {
                let mid = lo + (hi - lo) / 2;
                if let Some(solved) = preview(mid) {
                    lo = mid;
                    best = Some(solved);
                } else {
                    hi = mid;
                }
            }
            best
        })
    }

    pub(in super::super::super) fn plan_constructions(
        &mut self,
        d: &Driver<'_>,
        binding: Option<source::ConstructionUses<'_>>,
    ) {
        // A later use may pin the weak center before the binding is
        // captured. A mutable product column also needs its presence
        // flags up front, even if every field has a static type.
        if let Some(uses) = binding
            && (d.may_use_any || self.inferred_cell.is_some())
        {
            let mut centers = self.construction_centers();
            if (!centers.is_empty()
                || self.structured_cell()
                || self.inferred_cell.is_some() && uses.pending())
                && let Some(future) = self.later_constraints(d, uses)
            {
                self.restore_cell_row(d, &mut centers, &future);
                self.apply_literal_tops(&centers, &future);
            }
        }
        let Some(casts) = &mut self.casts else { return };
        if casts.construction.pending.is_empty() {
            return;
        }
        let parts = std::mem::take(&mut casts.construction.pending);
        let mut probe = self.probe();
        let _ = probe.solve();
        probe.align_constructions(&parts);
        // Ask for one type per weak parameter. No producer can force
        // another element to convert in the absence of an expectation.
        let mut centers = HashMap::new();
        let mut future = None;
        for part in &parts {
            let target = centers.entry(part.center).or_insert_with(|| {
                let ty = probe.cast_term(part.center, None).or_else(|| {
                    let uses = binding?;
                    future
                        .get_or_insert_with(|| {
                            let mut future = self.later_constraints(d, uses)?;
                            future.align_constructions(&parts);
                            Some(future)
                        })
                        .as_ref()?
                        .cast_term(part.center, None)
                })?;
                let TypeHead::Known(c) = ty.head else {
                    return None;
                };
                if !d.casts.accepts_head(part.module, c) {
                    return None;
                }
                let target = self.annotated_term(d, &ty)?;
                Some((Rc::new(ty), target))
            });
            let Some((ty, target)) = target.as_ref() else {
                self.flow(part.value, part.center);
                continue;
            };
            let checked = self.in_module(part.module, |g| g.expected(part.value, *target));
            self.flow(checked, *target);
            // The converted value supplies the resolved type, even if a cast
            // consumed the only lower bound from the original expression.
            self.flow(*target, part.center);
            self.casts
                .as_mut()
                .unwrap()
                .construction
                .plans
                .push((part.site.clone(), ty.clone()));
        }
    }

    pub(in super::super::super) fn take_constructions(&mut self, source: &mut Graph) {
        // Only completed plans survive a local component. Neither graph's
        // temporary ports have meaning in the other one.
        if let (Some(outer), Some(inner)) = (&mut self.casts, &mut source.casts) {
            outer
                .construction
                .plans
                .append(&mut inner.construction.plans);
        }
    }

    pub(in super::super::super) fn has_construction_plans(&self) -> bool {
        self.casts
            .as_ref()
            .is_some_and(|casts| !casts.construction.plans.is_empty())
    }

    pub(in super::super::super) fn publish_constructions(&mut self, decisions: &mut Decisions) {
        if let Some(casts) = &mut self.casts {
            decisions
                .construction_casts
                .extend(casts.construction.plans.drain(..));
        }
    }
}
