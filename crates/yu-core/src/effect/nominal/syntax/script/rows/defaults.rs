//! §§3.3, 3b.3, 4.3. A pattern default contributes its value and row
//! at the stage that binds the record. Spread lookups retain an open
//! condition until the field layout is known.
use super::*;

// The lexical site determines whether a nominal representation is
// visible. A single receiver can be read from more than one scope.
pub(super) type FieldReads = Arc<Product<text::FieldScope>>;

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug)]
pub(super) struct Layout {
    pub reads: Option<FieldReads>,
    pub id: Id,
    pub enum_parameters: Option<Arc<kinds::Parameters>>,
    pub optional: std::collections::BTreeSet<Field>,
    pub auto: bool,
    pub sources: Vec<Origin>,
    // An explicit sequence field is a checked view of the producer, not
    // a request to expose the producer's more specific container head.
    pub retain_field_view: bool,
    // Reopen an input row as field demands. Optional reads are not
    // additional producers of possibly absent fields.
    pub input: bool,
    // Only explicit rows at an invariant list boundary supply a
    // complete field set as part of the parameter's contract.
    pub declaration: Option<Arc<RecordPresence>>,
    pub spread: Option<Box<product::Spread<Ty>>>,
    pub open: bool,
}

impl Layout {
    // Every field is present and no other one can appear.
    pub(super) fn closed(&self) -> bool {
        self.optional.is_empty()
            && self.sources.is_empty()
            && self.spread.is_none()
            && !(self.open || self.auto || self.retain_field_view)
    }
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug)]
pub(super) enum Origin {
    Parameter(Id),
    Literal(Ty),
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Debug)]
pub(super) struct Choice<T> {
    // Pattern defaults carry their immediate row on a private arrow.
    // A spread can have a function payload without this extra layer.
    pub thunk: bool,
    // None: unconditional lower bound. An empty disjunction means every
    // path supplies a spread field. Otherwise retain the open sources.
    pub missing: Option<Vec<(Id, Field)>>,
    pub from: T,
    pub to: T,
}

impl<T> Choice<T> {
    pub(super) fn alternative(from: T, to: T) -> Self {
        Self {
            thunk: false,
            missing: None,
            from,
            to,
        }
    }
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug)]
pub(super) enum Template {
    Defaults { body: Ty, defaults: Vec<Choice<Ty>> },
    Positions(Vec<graph::Position<Ty, Vec<Id>>>),
}

#[derive(Clone)]
pub(super) struct BindingDefault {
    pub value: Id,
    pub key: Field,
    pub site: Node,
    pub view: Option<Rc<BindingPath>>,
    // These formals are abstract only inside this lexical scope.
    pub lambda_inputs: Vec<Rc<LambdaBinding>>,
}

pub(super) enum BindingPath {
    Value(Id),
    Field(Rc<Self>, Field),
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug)]
pub(super) struct RecordPresence {
    // The declared keys, before constraints can introduce producer fields.
    // Only named keys can be required for record defaults.
    pub written: Product<bool>,
}

impl RecordPresence {
    pub fn requires(&self, key: &Field) -> bool {
        self.written.get(key).copied().unwrap_or(false)
    }
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug)]
pub(super) struct RecordResultView {
    pub declared: Arc<RecordPresence>,
    pub children: Product<Arc<Self>>,
}

pub(super) struct LambdaBinding {
    pub inputs: Box<[Id]>,
    pub origin: Node,
}

#[derive(Clone)]
pub(super) struct OpenedProduct {
    pub demand: Id,
    pub required: Box<[Field]>,
}

#[derive(Clone)]
pub(super) struct Pending {
    pub site: Node,
    pub input: Id,
    pub callee: CallTarget,
    pub block_draws: Vec<source::BlockDraw>,
    pub args: Vec<(Id, Option<Id>, Node)>,
    pub now: Id,
    pub result: Id,
}

impl Template {
    pub fn instantiate(&self, g: &mut Graph, instance: &mut Instance, ty: &Ty) -> Id {
        let (body, defaults) = match self {
            Self::Positions(ds) => {
                for d in ds {
                    let input = instance.join(g, &d.input, Bound::NEVER);
                    let result = instance.open(g, &d.result, false);
                    let slot = graph::Position {
                        input,
                        index: d.index,
                        result,
                    };
                    #[cfg(test)]
                    if let (Some(owner), [i], Ty::Input(r, _)) =
                        (instance.stored, d.input.as_slice(), &d.result)
                    {
                        slot.observe_weak(g, owner, *i, d.index, *r);
                    }
                    g.positions.push(slot);
                }
                return instance.open(g, ty, true);
            }
            Self::Defaults { body, defaults } => (body, defaults),
        };
        instance.preserve_boundary = true;
        let root = instance.open(g, body, true);
        instance.preserve_boundary = false;
        g.boundaries.push(root);
        let mut edges = Vec::with_capacity(defaults.len());
        for link in defaults {
            let from = instance.open(g, &link.from, true);
            let to = instance.open(g, &link.to, false);
            if link.missing.is_some() {
                g.check_default(link, from);
            }
            edges.push((from, to));
        }
        for (link, (from, to)) in defaults.iter().zip(edges) {
            let missing = link.missing.as_ref().and_then(|refs| {
                refs.iter()
                    .map(|(id, k)| Some((*instance.records.get(id)?, k.clone())))
                    .collect::<Option<Vec<_>>>()
            });
            g.defaults.push(Choice {
                thunk: link.thunk,
                missing,
                from,
                to,
            });
        }
        root
    }
}

impl Graph {
    // A variable in 'a | int may itself be a record. Reopen its
    // lower bound without imposing its shape on the other summand.
    pub fn alternative(&mut self, from: Id, to: Id) {
        self.defaults.push(Choice::alternative(from, to));
    }

    pub fn positions(
        &mut self,
        mut f: CallTarget,
        args: Vec<(Id, Option<Id>, Node)>,
        now: Id,
        insert: bool,
        site: &Node,
    ) -> Id {
        if insert {
            let empty = self.port();
            self.product(empty, Product::new(), true);
            f = self.call_from_source(f, empty, None, now, site).into();
        }
        for (value, row, node) in args {
            let callee = f;
            let value = self.constructor_argument(callee, value, &node);
            f = self.call_from_source(f, value, row, now, site).into();
            // This records only a non-producer occurrence for later
            // dispatch. Failure diagnostics still see every producer.
            if !self.decision_only {
                self.argument_site(callee, &node);
            }
        }
        f.value()
            .expect("a positional call supplies at least one argument")
    }

    pub fn or_else(
        &mut self,
        record: Id,
        key: Field,
        supplied: Id,
        fallback: Id,
        conditional_row: Option<(Id, Id)>,
    ) -> Id {
        let result = self.port();
        let (from, to) = if let Some((effects, stage)) = conditional_row {
            let unit = self.literal(Bound::UNIT);
            let from = self.arrow(unit, fallback, effects);
            let row = self.row();
            let input = self.port();
            let to = self.arrow(input, result, row);
            self.include(row, stage);
            (from, to)
        } else {
            (fallback, result)
        };
        let value = self.port();
        self.flow(supplied, value);
        self.flow(result, value);
        self.optional.entry(record).or_default().insert(key.clone());
        self.defaults.push(Choice {
            thunk: conditional_row.is_some(),
            // A pattern default contributes both bounds to the arrow
            // regardless of which fields a future caller supplies. Only
            // spread lookup (no thunk) depends on the actual layout.
            missing: conditional_row.is_none().then(|| vec![(record, key)]),
            from,
            to,
        });
        value
    }

    fn resolve_call(&mut self, call: Pending, insert: bool) {
        self.enter_module(&call.site);
        let out = self.positions(call.callee, call.args, call.now, insert, &call.site);
        if !self.decision_only {
            self.plans.push((call.site, insert));
        }
        self.select_method(call.result, out);
        self.flow(out, call.result);
        if self.is_block_document(out) {
            self.mark_block_document(call.result);
        }
        for draw in call.block_draws {
            draw.resolve(self, out);
        }
    }

    pub fn solve(&mut self) -> Option<bool> {
        self.solve_from(None)
    }

    pub(super) fn solve_from(&mut self, parent: Option<&mut Graph>) -> Option<bool> {
        // The dot resolver must handle every opened numeric projection.
        // No auxiliary solve may silently drop these demands.
        if !self.positions.is_empty() {
            return None;
        }
        for (source, row) in std::mem::take(&mut self.pending_reads) {
            self.record_read_result(source, row, source);
            self.flow(source, row);
        }
        let mut ready = self.prepare_literals();
        if self.pending_calls.is_empty() {
            // A literal split invalidates the projection. A closed
            // model leaves the original alternative stream in place.
            let parent =
                parent.filter(|_| matches!(ready, None | Some(graph::ShapeWork::Closed(_))));
            return self.solve_defaults(ready.as_mut(), parent);
        }
        debug_assert!(ready.is_none());
        let mut pending = std::mem::take(&mut self.pending_calls);
        if self.products.is_empty() && self.automatic.is_empty() {
            for call in pending {
                self.resolve_call(call, false);
            }
            return self.solve_defaults(None, None);
        }
        while !pending.is_empty() {
            // Solve the formal and actual independently. Adding the
            // ordinary argument edge first could rule out omission.
            let mut probe = self.decision_probe();
            if !probe.solve_defaults(None, Some(self))? {
                self.product_error = probe.product_error;
                self.reference_operator_error = probe.reference_operator_error;
                self.failed_bound = probe.failed_bound;
                self.undeclared = probe.undeclared;
                return Some(false);
            }
            let mut facts = probe.receiver_facts();
            let count = pending.len();
            let mut later = Vec::new();
            for call in pending {
                match probe.accepts_empty(call.input) {
                    Some(true) => match facts.record_kind(call.args[0].0) {
                        Some(record) => self.resolve_call(call, !record),
                        None => later.push(call),
                    },
                    Some(false) => self.resolve_call(call, false),
                    None if facts.record_kind(call.input) == Some(false) => {
                        self.resolve_call(call, false);
                    }
                    None => later.push(call),
                }
            }
            if count == later.len() {
                // An unconstrained callback imposes no leading record.
                // Keep calls with a known optional domain suspended.
                let mut waiting = Vec::new();
                for call in later {
                    if probe.accepts_empty(call.input) == Some(true) {
                        waiting.push(call);
                    } else {
                        self.resolve_call(call, false);
                    }
                }
                if count == waiting.len() {
                    return None;
                }
                later = waiting;
            }
            pending = later;
        }
        self.solve_defaults(None, None)
    }

    fn solve_defaults(
        &mut self,
        ready: Option<&mut graph::ShapeWork>,
        parent: Option<&mut Graph>,
    ) -> Option<bool> {
        self.default_thunks
            .extend(self.defaults.iter().filter(|d| d.thunk).map(|d| d.to));
        if !self.has_structured_bounds() {
            debug_assert!(ready.is_none());
            for d in std::mem::take(&mut self.defaults) {
                self.flow(d.from, d.to);
            }
        }
        if self.defaults.is_empty() {
            return self.solve_inner(ready);
        }
        // First project the constraints with the conditional edges cut.
        // Width computes the remaining sources of possible absence.
        // A prepared model covers the cut. Only a continuation
        // would need a prefix of the original equations.
        let deferred = ready.is_some();
        let mut prefix = if deferred {
            None
        } else {
            self.default_prefix()
        };
        let mut aligned = None;
        // Only the cut sees the original graph. Its continuation may
        // add edges and uses at most the common ordered prefix.
        let mut copied = prefix.clone();
        let plan = ready.or(copied.as_mut());
        let mut open;
        let outcome;
        if let Some(parent) = parent.filter(|_| {
            self.defaults
                .iter()
                .all(|d| !d.thunk && d.missing.is_none())
        }) {
            // The decision itself can own the cut. Only a continuation
            // or a failure still needs the pristine projection.
            outcome =
                self.solve_cut_from(plan, &mut aligned, Some(graph::CutOrigin::Decision(parent)));
            if outcome == Some(true) && self.defaults.is_empty() {
                return outcome;
            }
            open = std::mem::replace(self, parent.decision_probe());
        } else {
            open = self.snapshot();
            outcome = open.solve_cut_from(plan, &mut aligned, Some(graph::CutOrigin::Saved(self)));
        }
        if !outcome? {
            self.product_error = open.product_error;
            self.reference_operator_error = open.reference_operator_error;
            self.failed_bound = open.failed_bound;
            self.undeclared = open.undeclared;
            return Some(false);
        }
        open.defaults
            .retain(|d| !d.missing.as_ref().is_some_and(Vec::is_empty));
        if open.defaults.is_empty() {
            *self = open;
            return Some(true);
        }
        if deferred {
            prefix = self.default_prefix();
        }
        self.solve_continuation(open, prefix.as_mut(), aligned)
    }
}
