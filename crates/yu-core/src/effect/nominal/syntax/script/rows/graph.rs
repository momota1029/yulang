//! One constraint system per SCC. An application connects its argument
//! to the input port and reads the result and the latent row together.
//! Value flow reverses in arrow inputs. Row flow is covariant.
use super::super::super::operators::Infix;
use super::super::lists::RowShape;
use super::*;
use std::collections::{HashSet, VecDeque};

mod bound_support;
mod cones;
pub(super) mod constructors;
mod envelope;
use cones::Cones;
pub(super) use envelope::{ShapeWork, support::ReceiverCut};
mod default_members;
#[cfg(test)]
mod default_probe;
mod default_reads;
mod default_shapes;
pub(super) use default_shapes::CutOrigin;
mod direct;
pub(super) use direct::{CallTarget, Stage};
mod flags;
mod incoming;
mod inputs;
mod origins;
mod ports;
mod positions;
mod receiver_facts;
mod receiver_sites;
pub(super) use receiver_facts::{Collection, ReceiverFacts};
pub(super) use receiver_sites::{Receiver, ReceiverSites};
mod sites;
mod slots;
mod visits;
mod weak_keys;
use incoming::Incoming;
pub(super) use origins::DemandSite;
pub(super) use positions::{Position, PositionConflict};

pub(super) type Id = usize;

// These keys are dense, compiler-assigned port numbers. Keep the
// randomized hasher for field names and other source-controlled keys.
pub(super) type PortMap<V> = rustc_hash::FxHashMap<Id, V>;
type PortSet = rustc_hash::FxHashSet<Id>;

#[derive(Clone)]
pub(super) struct WrittenStructureInput {
    pub declaration: Node,
    // The existing Display check requires the direct flat spelling;
    // linked declaration provenance alone is not its contract.
    pub direct_display: bool,
}

// Most expansions fit one or two arrows. Keep the child order when
// a larger product spills into a separate allocation.
type ExpandedPorts = smallvec::SmallVec<[Id; 4]>;

// Most product ports have just one neighbour. Two Ids fit in the
// space of a Vec header. Joins and fan-out keep their insertion order.
type ProductLinks = smallvec::SmallVec<[Id; 2]>;

// Preserve insertion order across collection, graph snapshots and SCC
// sweeps. A single edge and a binary join need no separate allocation.
type Predecessors = smallvec::SmallVec<[Id; 2]>;
type Successors = smallvec::SmallVec<[Id; 2]>;

#[derive(Clone, Copy)]
pub(super) struct Arrow<Out = Id> {
    pub input: Id,
    pub output: Out,
    pub latent: Id,
}

#[derive(Clone, Copy, Default)]
struct Port {
    result: lists::ResultKind,
    // Independent indices into the declaration and value arrays.
    arrow: slots::Slot,
    item: slots::Slot,
    flags: flags::Flags,
    // This is the written, resolved result cap, not an inferred demand.
    written_scalar_result: Option<Bound>,
    // Provenance for lambda lifting only. These producers have no
    // variable operand that could connect two arithmetic dictionaries.
    // This is neither an annotation nor an upper bound.
    closed_number: Option<Base>,
    // A list literal can share an invariant center with a fold seed.
    // Keep that origin even when the seed represents the whole class.
    item_origin: ItemOrigin,
    sequence: arrays::Occurrence,
    lower: Bound,
    upper: Option<Bound>,
}

impl Port {
    fn arrow_in(&self, i: Id, declarations: &[(Id, Arrow)], wide: &slots::Wide) -> Option<Arrow> {
        Some(declarations[wide.read(i, self.arrow)?].1)
    }

    // Both dictionary selection and the scalar shape check must wait for
    // the same producers, even when a sibling has supplied a literal.
    fn waiting(&self, open: bool) -> bool {
        (open || self.dividing()) && !self.annotated()
    }
}

#[derive(Clone, Copy)]
pub(super) enum MethodPlan {
    Effect(usize),
    ReadReference,
    RunReference,
}

#[derive(Clone)]
pub(super) enum ShapeWitness {
    Callee(Node),
    Argument(Node),
}

#[derive(Clone)]
pub(super) enum ProductError {
    Arity,
    Type,
    Shape(Box<ShapeMismatch>, Option<ShapeWitness>),
    ClosureResult(Bound, Option<Box<(Node, DemandSite)>>),
}

#[derive(Clone)]
struct StoredRow {
    actual: Id,
    allowed: Arc<[Key]>,
    reopened: bool,
}

impl ProductError {
    pub fn diagnostic(self, d: &Driver<'_>, site: &Node) -> Diagnostic {
        match self {
            Self::Arity => error(site, Cause::Arity),
            Self::Type => mismatch(site),
            Self::Shape(shape, witness) => {
                let mut issue = mismatch(site);
                match witness {
                    Some(ShapeWitness::Callee(node)) => {
                        issue.origins = origins::application(d, &node, &shape);
                    }
                    Some(ShapeWitness::Argument(arg)) if arg.ancestors().any(|n| n == *site) => {
                        issue = mismatch(&arg);
                    }
                    _ => {}
                }
                issue.shape = Some(shape);
                issue
            }
            conflict @ Self::ClosureResult(..) => {
                let mut issue = mismatch(site);
                conflict.explain_closure_result(d, &mut issue);
                issue
            }
        }
    }

    fn explain_closure_result(&self, d: &Driver<'_>, issue: &mut Diagnostic) {
        let Self::ClosureResult(required, sites) = self else {
            return;
        };
        issue.shape = Some(Box::new(ShapeMismatch {
            actual: "function".into(),
            required: required.to_string(),
            related: None,
        }));
        issue.origins = sites
            .as_ref()
            .and_then(|sites| origins::closure_result(d, &sites.0, &sites.1));
    }
}

#[derive(Clone)]
pub(super) struct InfixCall {
    pub node: Node,
    pub owner: usize,
    pub op: Infix,
    pub site: u32,
    pub left: Id,
    pub right: Id,
    pub now: Id,
    pub result: Id,
}

// A single solve_with owns these allocations. Fresh component graphs
// start at port zero. Even a suspended attempt must drop all predecessors
// before the next one, and snapshots and nested solves keep their own data.
#[derive(Default)]
pub(super) struct Buffers {
    ports: ports::Ports<Port>,
    before: inputs::Inputs,
    arrows: ports::Ports<(Id, Arrow)>,
    stages: ports::Ports<(Id, Stage)>,
    rows: inputs::Rows,
    pending: VecDeque<(Id, Id)>,
}

impl Buffers {
    pub(super) fn use_for<T>(&mut self, mut g: Graph, check: impl FnOnce(&mut Graph) -> T) -> T {
        debug_assert!(
            g.ports.is_empty() && g.arrows.is_empty() && g.rows.is_empty() && g.pending.is_empty()
        );
        g.ports = std::mem::take(&mut self.ports);
        g.before = std::mem::take(&mut self.before);
        g.arrows = std::mem::take(&mut self.arrows);
        debug_assert!(!g.has_direct());
        g.direct.stages = std::mem::take(&mut self.stages);
        g.rows = std::mem::take(&mut self.rows);
        g.pending = std::mem::take(&mut self.pending);
        let result = check(&mut g);
        g.ports.clear();
        g.before.reset();
        g.arrows.clear();
        g.direct.stages.clear();
        g.rows.clear();
        g.pending.clear();
        self.ports = g.ports;
        self.before = g.before;
        self.arrows = g.arrows;
        self.stages = g.direct.stages;
        self.rows = g.rows;
        self.pending = g.pending;
        result
    }
}

#[derive(Clone)]
pub(super) struct FieldUses {
    // Stable until solving starts. A capture needs the declaration
    // even when the local binding is subsequently read via an alias.
    pub projection: usize,
    pub reads: Vec<Id>,
}

#[derive(Clone)]
pub(super) enum Comparison {
    Equality,
    Order {
        site: Option<Node>,
        // Only methods visible at the written operator can override
        // its primitive domain when a later call supplies the receiver.
        methods: Option<Arc<[String]>>,
    },
}

#[derive(Clone, Default)]
pub(super) struct Graph {
    // Evaluation evidence attached to source occurrences, never ordinary
    // type ports. A call result may share a port with the function body
    // without sharing the evidence that evaluating it supplies a value.
    source_closures: Option<Box<HashMap<Node, Node>>>,
    applications: Option<Box<Vec<constructors::Use>>>,
    opaque_applications: Option<Box<Vec<(Id, Node)>>>,
    pub(super) local_result_plans: Option<Box<Vec<(Node, Vec<u32>, Data)>>>,
    pub(super) result_calls: Option<Box<Vec<source::ResultCall>>>,
    applied_fields: Option<Box<Vec<(Id, Node)>>>,
    enum_parameters: kinds::Descriptions,
    // Evidence tied to a newly produced value and its evaluation site,
    // not to the value's type or to a later read of an alias.
    pub(super) strict_exit: Option<Box<PortMap<(Node, Key)>>>,
    pub(super) selections: Option<Arc<source::Selection>>,
    casts: Option<Box<casts::Boundaries>>,
    evidence: Option<Rc<Evidence>>,
    option_owner: Option<usize>,
    pub shared: stored::Slots,
    shared_fields: HashMap<(Id, Field), Id>,
    projection_origins: HashMap<Id, Id>,
    pub(super) weak_names: HashSet<Id>,
    // Set only in the closed module graph, after collecting weak uses.
    pub(super) weak_unary: Option<Box<weak_keys::Bindings>>,
    // §6.3. At module closure each stored operator needs one
    // dictionary, including when a wrapper also exposes its inputs.
    pub(super) weak_operators: PortSet,
    limits: Vec<shared::Limit<Id>>,
    #[cfg(test)]
    shared_rows: Vec<(Id, Id)>,
    #[cfg(test)]
    pub prerequisite_reports: Vec<String>,
    #[cfg(test)]
    pub guards: Vec<Id>,
    #[cfg(test)]
    reads: Vec<(Id, Id, Id)>,
    #[cfg(test)]
    upper_uses: upper_probe::Inputs,
    ports: ports::Ports<Port>,
    bound_support: bound_support::Support,
    before: inputs::Inputs,
    arrows: ports::Ports<(Id, Arrow)>,
    direct: direct::Direct,
    wide_arrows: slots::Wide,
    wide_items: slots::Wide,
    has_top: bool,
    // A speculative solve normally only reads the source witnesses.
    // Keep the propagated demands and all mutable constraints per graph.
    origins: sites::SiteTable<origins::Sites>,
    demands: PortMap<DemandSite>,
    dispatch: sites::SiteTable<representations::Sites>,
    // Direct source calls, keyed by (receiver, scalar input, answer).
    // Forwarded and inherited premises have no occurrence here.
    direct_inputs: HashMap<(Id, Id, Id), Node>,
    pub(super) inner_fixed_roles: Vec<(Node, Rc<HashMap<usize, Base>>)>,
    pub(super) inner_calls: Vec<(Node, representations::Arguments)>,
    pub(super) lambda_slots: Vec<(Node, Arc<representations::Bindings>)>,
    pub(super) local_numbers: Vec<(Node, arithmetic::Plan)>,
    role_slots: Option<Box<representations::RoleSlots>>,
    #[cfg(test)]
    pub(super) openings: Vec<stored::replay::Opening>,
    pub(super) inner_representations: Vec<(Node, Base)>,
    pub failed_bound: Option<Box<origins::BoundFailure>>,
    pub undeclared: Option<Operation>,
    signatures: HashMap<Id, Rc<signature::Signature>>,
    named_values: HashMap<Id, Id>,
    // Variables of complete signatures, with their recursive instances.
    quantified: HashMap<Id, Vec<Id>>,
    signed: HashSet<Id>,
    // Arguments of polymorphic operations, which no row mentions.
    pub(super) sent: Vec<Id>,
    // Those which are sent with, or received from, an operation.
    live: HashSet<Id>,
    // Values captured by a local function belong to its enclosing scope.
    pub(super) environment: Vec<Id>,
    // (abstract type, arm result to check for escaping variables).
    rigid: Vec<(Id, Id)>,
    // Each arm closes its own row variables, just like its value variables.
    pub(super) local_rows: Vec<(Vec<Id>, Id, Id)>,
    pub(super) pure_rows: Vec<Id>,
    stored_rows: PortMap<StoredRow>,
    probing: bool,
    // Discard after receiver or argument selection. Never project this
    // graph as a scheme, or install it as the solution of a definition.
    pub(super) decision_only: bool,
    comparisons: Vec<(Id, Id, Comparison)>,
    pub order_error: Option<Node>,
    #[cfg(test)]
    pub(super) local_report: Option<Box<str>>,
    #[cfg(test)]
    family_graph: Option<Box<str>>,
    // A list port owns an invariant element center. An unresolved +
    // supplies shape equalities, never evidence that the shape is list.
    // Original key to physical owner. The item lives only in ports.
    list_heads: PortMap<Id>,
    containers: PortMap<Container>,
    // The local port, live sequence slot and source occurrence. Publish
    // bounds only after solving the complete statement.
    sequence_cells: Vec<arrays::SequenceCell>,
    pub(super) dense_ops: Vec<(Id, Id, Id, Arithmetic)>,
    variants: PortMap<(Head, Id)>,
    // Receivers.construct_valid. A projected constructor whose entire
    // argument tuple consists of closed nominal types has no scalar,
    // list center, row or free parameter to instantiate.
    closed_nominals: PortSet,
    outputs: Option<attached::OutputLayouts>,
    scalar_methods: attached::ScalarMethods,
    enum_sites: PortMap<bool>,
    // A written enum fixes both the declaration demanded of incoming
    // values and the one that every read supplies to a pattern.
    declared_variants: PortSet,
    // Receiver, optional role key (absent for Fold), associated result.
    pub elements: Vec<(Id, Option<Selector>, Id)>,
    // Invariant contents of the reference, index, replacement.
    pub indexed_writes: Vec<(Id, Id, Id, Option<Id>, super::super::casts::Module)>,
    pub reference_centers: Vec<columns::Site>,
    // Only present while preparing columns across linked statements.
    pub linked_cells: Option<Box<PortMap<Id>>>,
    // Empty list uses and callbacks with a list input can acquire
    // their concrete row shape only after value flow has been solved.
    pub(super) column_sites: Vec<columns::Site>,
    // Original closed application syntax, never a constructor's inferred
    // argument or a record obtained by solving a lower bound.
    pub closed_record_annotations: PortMap<Node>,
    pub closed_record_references: PortMap<Node>,
    pub field_limits: HashMap<Id, Id>,
    pub field_checks: Vec<Node>,
    pub field_uses: HashMap<Id, FieldUses>,
    pub reference_checks: Vec<Node>,
    // The element's invariant arguments were checked on the list edge.
    // Preserve the declaration, including for an empty list.
    pub enum_lists: Vec<(Node, usize)>,
    pub list_constructions: Vec<(Node, Id)>,
    // Index into list_constructions for an unannotated mutable binding.
    pub inferred_cell: Option<usize>,
    // Only the disposable construction graph needs to know which
    // element projections supply role inputs at later uses.
    cell_role_inputs: Option<Box<PortSet>>,
    pub top_lists: Vec<(Node, AnyPosition)>,
    pub top_cells: Vec<(Node, Rc<ItemCenter>)>,
    pub binding_arrows: Vec<(Node, Id)>,
    pub binding_arrow_rows: Vec<(Id, Node, Permission)>,
    pub float_cells: rustc_hash::FxHashMap<Node, bool>,
    pub column_plans: Vec<(Node, ColumnPlan)>,
    assumed: prerequisites::Assumptions,
    pub product_error: Option<ProductError>,
    pub reference_operator_error: Option<Node>,
    pub selection_error: Option<SelectionError>,
    pub displays: Vec<(Id, Formatting)>,
    pub(super) explicit_display: PortSet,
    pub display_sites: Vec<Node>,
    pub keyed_sites: Vec<Node>,
    pub operand_sites: Vec<Node>,
    pub callback_inputs: Vec<(Node, Rc<Expected>)>,
    pub receiver_sites: Vec<(Node, Arc<str>)>,
    list_sites: PortMap<bool>,
    sequence_consumers: PortSet,
    // Indexed sites before alignment, their open head transfers after it.
    indexed_inputs: PortMap<ProductLinks>,
    pub general_empty: HashSet<Id>,
    pub locals: HashMap<Id, Rc<stored::Local>>,
    early_results: Vec<(Id, Id)>,
    pub operators: Vec<(Id, Id, Arithmetic)>,
    pub operator_sites: sites::SiteTable<HashMap<Id, Vec<arithmetic::Site>>>,
    pub products: PortMap<product::FieldPorts>,
    /// A writable projection also feeds its new value back into the selected slot.
    pub field_writes: PortSet,
    pub tuple_reads: Vec<Id>,
    pub positions: Vec<Position<Id>>,
    pub field_reads: PortMap<defaults::FieldReads>,
    pub pending_reads: Vec<(Id, Id)>,
    product_inputs: PortMap<ProductLinks>,
    pub provided: PortSet,
    pub spreads: std::collections::BTreeMap<Id, product::Spread<Id>>,
    open_records: HashSet<Id>,
    pub optional: HashMap<Id, std::collections::BTreeSet<Field>>,
    pub automatic: HashSet<Id>,
    pub defaults: Vec<Choice<Id>>,
    // Written record views are static boundaries; a producer behind
    // an optional annotation does not make the field required again.
    pub declared_record_presence: HashMap<Id, Arc<defaults::RecordPresence>>,
    pub list_cases: Vec<Rc<source::ListCase>>,
    pub result_record_views: HashMap<Id, Arc<defaults::RecordResultView>>,
    // When redrawing a scheme, a checked record is itself the producer
    // of its field heads. Keep earlier origins only for its own opening.
    pub(super) sealed_record_views: PortSet,
    result_record_projections: HashMap<Id, (Id, Field)>,
    pub binding_defaults: Vec<defaults::BindingDefault>,
    strict_binding_fields: Vec<(Id, Field, Node)>,
    strict_binding_views: Vec<(Id, Node)>,
    strict_called_products: Vec<(Id, Node)>,
    pub opened_products: HashMap<Id, Vec<defaults::OpenedProduct>>,
    product_bounds: PortMap<Vec<Id>>,
    // Ordinary covariant arm-result joins, not pattern binding alternatives
    // or the shared invariant center of a collection.
    covariant_joins: PortMap<Id>,
    pub template: Option<Box<Graph>>,
    pub pending_calls: Vec<defaults::Pending>,
    pub pending_infix: Vec<InfixCall>,
    pub local_groups: Vec<(Node, Rc<bindings::Group>)>,
    pub plans: Vec<(Node, bool)>,
    // Positions before the last named field. The final arrow input
    // determines which of them can run only after packing the record.
    pub buffered: Vec<(Node, Id)>,
    pub settled_buffers: Vec<(Node, bool)>,
    pub methods: Vec<(Node, MethodPlan)>,
    required: PortMap<width::Required>,
    value_roots: Vec<Id>,
    row_roots: Vec<Id>,
    rows: inputs::Rows,
    pub(super) repeated: HashSet<Id>,
    // Inputs of a choice row are mutually exclusive. Tests, guards,
    // and all following expressions use separate, additive edges.
    choices: PortSet,
    conditions: Option<Box<replay::Conditions>>,
    shots: Option<Box<shots::Shots>>,
    pub(super) last: HashMap<Id, Last>,
    pub(super) repeated_emissions: HashSet<(Id, Key)>,
    before_collapse: Option<Box<families::count::Projection>>,
    operations: Vec<(Id, Operation)>,
    siblings: Option<Rc<HashMap<u64, Box<[u64]>>>>,
    // The input and private filters of an ordinary callback. Never mark
    // a shared output, which can also carry a direct computation.
    pub(super) callback_rows: PortSet,
    conversions: HashMap<(Id, Key), (Id, Operation)>,
    families: Option<Box<families::Routes>>,
    visible: Vec<routes::Visible>,
    handled: sites::SiteTable<PortMap<Vec<Key>>>,
    closures: closures::Closures,
    pub(super) simple_value_bindings: Option<Vec<(rowan::TextRange, Id)>>,
    pub grants: HashMap<Id, Grant>,
    // Formal value port -> row of the computation that produces it.
    pub computations: HashMap<Id, Id>,
    // Checked while building the source graph: these ports have an
    // explicit computation annotation on a formal parameter.
    // Transported computations are not new formal bindings.
    pub written_computation_inputs: PortSet,
    // A written structure input belongs to its original declaration.
    // This tracks the source binding, not a constructed nominal value.
    pub written_structure_inputs: PortMap<WrittenStructureInput>,
    // Lexically captured inputs with written named layouts retain their
    // exact declaration through a lexical lift. This is not a new
    // written formal or a Display witness.
    pub captured_structure_inputs: PortSet,
    // A common input sends the computation to each alternative.
    // Permissions and subtraction belong to the individual paths.
    alternatives: HashMap<Id, Vec<Id>>,
    // Reopened contracts are not in-scope method evidence. They become
    // input grants only if an unsaturated arrow crosses this interface.
    pub opened: HashMap<Id, Grant>,
    pub members: Vec<Id>,
    // Already solved arrows contribute role inputs without introducing
    // another hygiene boundary during module projection.
    pub projections: Vec<Id>,
    pub initializer: Option<Id>,
    pub boundaries: Vec<Id>,
    parameters: sites::SiteTable<Vec<routes::Parameter>>,
    exits: PortMap<routes::Exit>,
    #[cfg(test)]
    replay: Option<Box<routes::observations::Replay>>,
    // Keep a path or a two-way branch inline, including repeated destinations.
    next: Vec<Successors>,
    calls: HashMap<Id, (Id, Permission)>,
    // A recursive slot can itself be selected, as well as receiving
    // values from other slots. Separate uses name each slot directly.
    receiver_slots: HashSet<Id>,
    pub(super) default_thunks: Vec<Id>,
    pending: VecDeque<(Id, Id)>,
}

impl Graph {
    // The open definition imposed this demand on both payloads.
    // Keep that requirement even if the field is supplied. Neither
    // the fallback's result nor its effects flow to the caller here.
    pub(super) fn check_default(&mut self, link: &Choice<Ty>, from: Id) {
        let (value, demand) = match (&link.to, self.arrow_at(from)) {
            (Ty::Arrow(_, _, out), Some(a)) if link.thunk => (a.output, out.as_ref()),
            _ => (from, &link.to),
        };
        if matches!(
            demand,
            Ty::Product(..) | Ty::List(..) | Ty::Enum(..) | Ty::Packed(..) | Ty::Input(_, Some(_))
        ) {
            let check = Instance::default().open(self, demand, false);
            self.flow(value, check);
        }
    }

    // With a field or scalar demand, both alternatives still have to
    // meet it. Only defer choices whose target is a free output leaf.
    pub(super) fn has_structured_bounds(&self) -> bool {
        !self.products.is_empty() || !self.list_heads.is_empty() || !self.variants.is_empty()
    }

    fn include_default(&mut self, open: &Graph, d: &Choice<Id>, reads: &[bool]) {
        let thunks = if d.thunk {
            self.arrow_at(d.from).zip(self.arrow_at(d.to))
        } else {
            None
        };
        let (source, target) = thunks.map_or((d.from, d.to), |(a, b)| (a.output, b.output));
        let structural = open.has_product(source)
            || (d.missing.is_none() && (open.has_list(source) || open.has_variant(source)));
        // DefaultTuple.both. A positional projection is already a
        // demand for a product, even before we know its arity. The
        // probe must see the same alternatives as an ordinary join.
        let projected = d.missing.is_none() && reads.get(target) == Some(&true);
        #[cfg(test)]
        if structural && open.free_leaf(target) && d.missing.is_none() && !reads.is_empty() {
            default_probe::demanded(open, &self.tuple_reads, target, projected);
        }
        if !structural || !open.free_leaf(target) || projected {
            self.flow(d.from, d.to);
            return;
        }
        if let Some((a, b)) = thunks {
            // Decompose the private arrow as in align_products, keeping
            // the structural lower bound separate from its activation.
            self.flow(b.input, a.input);
            self.forward(a.latent, b.latent);
        }
        self.product_bounds.entry(target).or_default().push(source);
    }

    fn free_leaf(&self, id: Id) -> bool {
        self.leaf(id) && self.ports[id].upper.is_none()
    }

    pub(super) fn leaf(&self, id: Id) -> bool {
        let port = &self.ports[id];
        let leaf = !(port.has_product()
            || port.has_variant()
            || port.item.is_some()
            || port.arrow.is_some());
        debug_assert_eq!(
            leaf,
            !self.products.contains_key(&id)
                && !self.has_list(id)
                && !self.variants.contains_key(&id)
                && port.arrow.is_none()
        );
        leaf
    }

    // A helper can call this method through an instantiated dictionary.
    // Use the solved call sites, including implicit bracket selections.
    pub(super) fn method_calls(&self) -> attached::Calls {
        if self.keyed_sites.is_empty()
            && self.methods.is_empty()
            && self.arrows.is_empty()
            && !self.has_direct()
        {
            attached::Calls::Leaf
        } else {
            attached::Calls::MayReenter
        }
    }

    // Keep the legacy discovery order for clients which retain a sequence.
    // Use mark_interface for sets of positions (Sparse.Report.unchanged).
    fn interface(&self, roots: impl IntoIterator<Item = Id>, each: impl FnMut(Id, bool)) {
        self.signed_interface(roots.into_iter().map(|i| (i, true)).collect(), each)
    }

    fn signed_interface(
        &self,
        mut work: smallvec::SmallVec<[(Id, bool); 4]>,
        mut each: impl FnMut(Id, bool),
    ) {
        // Each port has two independent visits. As in mark_interface,
        // the storage for the ports bounds the encoded index.
        const { assert!(size_of::<Port>() >= 2) }
        let mut seen = VisitMarks::default();
        while let Some((i, pos)) = work.pop() {
            if !seen.insert(2 * i + usize::from(pos)) {
                continue;
            }
            each(i, pos);
            if pos && self.leaf(i) && !self.product_bounds.is_empty() {
                visit(
                    self.value_root(i),
                    |j| &self.before[j],
                    |j| {
                        work.extend(
                            self.product_bounds
                                .get(&j)
                                .into_iter()
                                .flatten()
                                .map(|&v| (v, true)),
                        );
                    },
                );
            }
            if let Some(a) = self.arrow_at(i) {
                work.extend([(a.input, !pos), (a.output, pos)]);
            } else if let Some(child) = self.list_center(i) {
                work.push((child, pos));
            } else if let Some((_, child)) = self.variants.get(&i) {
                work.push((*child, pos));
            } else if let Some(fields) = self.products.get(&i) {
                work.extend(
                    fields
                        .iter()
                        .filter(|(k, _)| pos || self.exposes(i, k))
                        .map(|(_, &child)| (child, pos)),
                );
            }
        }
    }

    // §4.7 and InitializerInputs.no_early_dictionary. Negative slots of
    // the entire binding are open at every dictionary wave. This also
    // reaches callbacks under products. Waiting until solve_bounds or
    // adding only an outer arrow can freeze a literal's dictionary.
    fn element_inputs(&self) -> HashSet<Id> {
        let mut inputs: HashSet<_> = self.elements.iter().map(|d| d.2).collect();
        self.mark_interface(
            self.members
                .iter()
                .chain(&self.projections)
                .chain(&self.initializer)
                .copied(),
            |id, pos| {
                if !pos {
                    inputs.insert(id);
                }
            },
        );
        #[cfg(test)]
        upper_probe::sparse::inputs(self, &inputs);
        inputs
    }

    pub(super) fn next_port(&self) -> Id {
        self.ports.len()
    }

    pub fn port(&mut self) -> Id {
        let i = self.ports.len();
        #[cfg(test)]
        self.upper_uses.fresh(i);
        self.ports.push(Port::default());
        i
    }

    pub fn literal(&mut self, x: Bound) -> Id {
        let i = self.port();
        self.ports[i].lower = x;
        if x != Bound::NEVER {
            self.bound_support.supply(i);
        }
        i
    }

    pub(super) fn number(&mut self, b: Base) -> Id {
        let i = self.literal(Bound::scalar(b));
        self.ports[i].closed_number = Some(b);
        i
    }

    // Forcing yields a value. Its aliases must not force it again,
    // but C-style omission still needs the declared domain (§3.3).
    pub fn forced_value(&mut self, input: Id) -> Id {
        let value = self.port();
        #[cfg(test)]
        self.upper_uses.copy(input, value);
        if let Some(cap) = self.ports[input].upper {
            self.bound_support.cap(value);
            self.ports[value].upper = Some(cap);
        }
        self.flow(input, value);
        value
    }

    // As for a reopened 'a | int, keep a possible structural branch
    // separate when the other branch already contributes a scalar.
    pub fn join_values(&mut self, left: Id, right: Id) -> Id {
        let out = self.port();
        self.branches(out, [left, right]);
        if self.ports[left].top() || self.ports[right].top() {
            self.annotate_top(out);
            return out;
        }
        if self.is_block_document(left) && self.is_block_document(right) {
            self.mark_block_document(out);
        }
        if self.ports[left].result == lists::ResultKind::Empty
            && self.ports[right].result == lists::ResultKind::Empty
        {
            self.ports[out].result = lists::ResultKind::Empty;
        }
        for (source, other) in [(left, right), (right, left)] {
            if self.ports[other].lower != Bound::default()
                && self.ports[source].lower == Bound::default()
            {
                self.alternative(source, out);
            } else {
                self.flow(source, out);
            }
        }
        out
    }

    pub fn join_branch_values(&mut self, left: Id, right: Id) -> Id {
        let out = self.join_values(left, right);
        self.note_branch_join(out);
        out
    }

    pub fn note_branch_join(&mut self, out: Id) {
        // Ports are append-only. A snapshot copies both the port
        // flags and the set, which still determines iteration order.
        self.ports[out].set_branch_join(true);
        self.insert_join(out);
    }

    fn branch_join(&self, id: Id) -> bool {
        let joined = self.ports[id].branch_join();
        debug_assert_eq!(
            joined,
            self.covariant_joins.contains_key(&self.logical_id(id))
        );
        joined
    }

    // §6.3. Even an apparently numeric port may also receive an
    // input variable when an application or a recursive edge closes.
    pub fn arithmetic(&mut self, a: Id, b: Id, op: Infix, site: u32) -> Option<Id> {
        self.arithmetic_at(a, b, op, site, None)
    }

    pub(in super::super) fn arithmetic_member(
        &mut self,
        a: Id,
        b: Id,
        op: Infix,
        site: u32,
        member: &Node,
        solved: &Self,
        calls: &PortMap<Option<(Id, Node)>>,
    ) -> Option<Id> {
        let argument = Self::reference_operator_argument(a, b, member, solved, calls);
        self.arithmetic_at(a, b, op, site, argument)
    }

    fn arithmetic_at(
        &mut self,
        a: Id,
        b: Id,
        op: Infix,
        site: u32,
        argument: Option<Node>,
    ) -> Option<Id> {
        let op = Arithmetic::read(op)?;
        let carrier = self.port();
        self.flow(a, carrier);
        self.flow(b, carrier);
        let out = if op == Arithmetic::Div {
            self.port()
        } else {
            carrier
        };
        self.operator_sites
            .edit()
            .insert(carrier, vec![arithmetic::Site::Operation(site)]);
        self.dense_ops.push((a, b, carrier, op));
        self.ports[out].closed_number = self.closed_arithmetic(a, b, op);
        if let Some(argument) = argument {
            self.origins
                .edit()
                .reference_operator_arguments
                .insert(carrier, argument);
        }
        self.request(carrier, out, op);
        Some(if op == Arithmetic::Eq {
            self.literal(Bound::scalar(Base::Bool))
        } else {
            out
        })
    }

    pub fn record_kind(&self, id: Id) -> Option<bool> {
        self.record_kind_with(id, || {
            let mut concrete = false;
            visit(
                id,
                |i| &self.before[i],
                |i| concrete |= self.ports[i].lower != Bound::default(),
            );
            concrete
        })
    }

    fn record_kind_with(&self, id: Id, concrete: impl FnOnce() -> bool) -> Option<bool> {
        if let Some(fields) = self.products.get(&id) {
            return Some(!product::tuple(fields));
        }
        let p = &self.ports[id];
        if p.top()
            || p.arrow.is_some()
            || p.upper.is_some()
            || p.lower != Bound::default()
            || self.has_list(id)
            || self.has_variant(id)
        {
            return Some(false);
        }
        concrete().then_some(false)
    }

    // A closed scalar use contributes a constant to the shared
    // lower bound. Joining it here avoids one incoming vertex per
    // use, which every exported alias would otherwise traverse.
    pub fn supply(&mut self, i: Id, b: Bound) {
        self.ports[i].lower = self.ports[i].lower.join(b);
        self.bound_support.supply(i);
    }

    pub fn unconstrained(&self, id: Id) -> bool {
        !self.ports[id].top() && self.free_leaf(id) && self.receiver_bound(id) == Bound::NEVER
    }

    pub fn require(&mut self, i: Id, b: Bound) {
        #[cfg(test)]
        source_probe::require(self, i, b);
        #[cfg(test)]
        self.upper_uses.add(i, b);
        let p = &mut self.ports[i];
        self.bound_support.cap(i);
        p.upper = Port::meet(p.upper, Some(b));
    }

    // §4.2. Every caller sees the declared value type. Unlike an
    // inferred demand it is also a source, including in a cycle.
    pub fn annotate(&mut self, i: Id, b: Bound) {
        self.require(i, b);
        let port = &mut self.ports[i];
        port.lower = port.lower.join(b);
        self.bound_support.annotate(i);
        port.set_annotated(true);
    }

    // Follow the same incoming edges for nominal selection and the
    // effect-method fallback. A union with a non-string alternative cannot select a string method.
    pub fn companion<'a>(&self, i: Id, all: &text::Lookup<'a>) -> Option<&'a text::Interface> {
        self.companion_with(i, all, || self.receiver_bound(i))
    }

    fn companion_with<'a>(
        &self,
        i: Id,
        all: &text::Lookup<'a>,
        lower: impl FnOnce() -> Bound,
    ) -> Option<&'a text::Interface> {
        if self.has_list(i) {
            all.get(text::LIST)
        } else if let Some((head, _)) = self.variants.get(&i) {
            match head.owner {
                Nominal::Enum(id) | Nominal::MultiEnum(id) => all.enumeration(id),
                Nominal::Reference => all.get(text::STR_REF),
                Nominal::Opaque(name) => {
                    all.get(name).or_else(|| all.get(name.rsplit_once("::")?.0))
                }
                _ => None,
            }
        } else {
            let bound = lower();
            if bound == Bound::scalar(Base::Str) {
                all.get(text::STRINGS)
            } else if bound == Bound::scalar(Base::Float) {
                all.get(text::FLOATS)
            } else {
                None
            }
        }
    }

    pub fn receiver_bound(&self, i: Id) -> Bound {
        self.receiver_evidence(i, |_| {})
    }

    fn receiver_evidence(&self, i: Id, mut observe: impl FnMut(Id)) -> Bound {
        let mut lower = Bound::default();
        visit(
            i,
            |k| &self.before[k],
            |k| {
                lower = lower.join(self.ports[k].lower);
                observe(k);
            },
        );
        lower
    }

    pub fn row(&mut self) -> Id {
        self.rows.new_row()
    }

    pub fn include(&mut self, from: Id, to: Id) {
        if from != to {
            self.rows.include(from, to);
        }
    }

    pub fn choice(&mut self, to: Id) -> Id {
        let row = self.row();
        self.choices.insert(row);
        self.include(row, to);
        row
    }

    pub fn emit(&mut self, op: Operation, to: Id) {
        self.operations.push((to, op));
    }

    pub fn forward(&mut self, from: Id, to: Id) {
        if from != to {
            self.rows.forward(from, to);
        }
    }

    fn forwarding(&self, to: Id) -> Option<&[Id]> {
        self.rows.forwarding(to)
    }

    // A conversion emits its target only if the source reaches this
    // boundary. Other keys, including the residual of a callback, pass.
    pub fn convert(
        &mut self,
        from: Id,
        to: Id,
        pairs: impl Iterator<Item = (Operation, Operation)>,
    ) {
        let mut keys = Vec::new();
        for (input, output) in pairs {
            let key = (input.parent, input.op);
            keys.push(key);
            self.conversions.insert((from, key), (to, output));
        }
        if keys.is_empty() {
            self.include(from, to);
        } else {
            self.residual(from, keys, to);
        }
    }

    // MethodCallbacks.residual_iff. Check the residual locally, but
    // retain the unfiltered row for the next instantiation. The caller
    // may pass an operation even without granting access to handlers.
    pub fn check_stored_row(&mut self, actual: Id, allowed: Arc<[Key]>, reopened: bool) {
        let rest = if allowed.is_empty() {
            actual
        } else {
            let rest = self.row();
            self.residual(actual, allowed.to_vec(), rest);
            rest
        };
        self.pure_rows.push(rest);
        self.stored_rows.insert(
            rest,
            StoredRow {
                actual,
                allowed,
                reopened,
            },
        );
    }

    pub fn residual(&mut self, action: Id, handled: Vec<(u64, u64)>, to: Id) -> Id {
        let r = self.row();
        self.handled.edit().insert(r, handled);
        self.include(action, r);
        self.include(r, to);
        r
    }

    pub fn visible(&self, row: Id) -> &[Operation] {
        self.visible
            .get(row)
            .map_or(&[], routes::Visible::operations)
    }

    pub fn arrow(&mut self, input: Id, output: Id, latent: Id) -> Id {
        let i = self.port();
        self.install_arrow(
            i,
            Arrow {
                input,
                output,
                latent,
            },
        );
        i
    }

    fn install_arrow(&mut self, i: Id, a: Arrow) {
        assert!(self.ports[i].arrow.is_none());
        self.ports[a.input].sequence.mark_domain();
        self.ports[i].arrow = self.wide_arrows.store(i, self.arrows.len());
        self.arrows.push((i, a));
    }

    fn arrow_at(&self, i: Id) -> Option<Arrow> {
        self.ports[i].arrow_in(i, &self.arrows, &self.wide_arrows)
    }

    fn initial_arrows(&self) -> shape::Arrows<'_> {
        shape::Arrows {
            len: self.ports.len(),
            entries: &self.arrows,
        }
    }

    pub(super) fn mark_block_document(&mut self, value: Id) {
        self.ports[value].set_block_document(true);
    }

    pub(super) fn is_block_document(&self, value: Id) -> bool {
        self.ports[value].block_document()
    }

    pub(super) fn arrow_output(&self, i: Id) -> Option<Id> {
        Some(self.arrow_at(i)?.output)
    }

    pub(super) fn arrow_input(&self, i: Id) -> Option<Id> {
        Some(self.arrow_at(i)?.input)
    }
    pub(super) fn request_format(&mut self, receiver: Id, role: Formatting, explicit: bool) {
        self.displays.push((receiver, role));
        if explicit && role == Formatting::Display {
            self.explicit_display.insert(receiver);
        }
    }

    pub fn is_arrow(&self, i: Id) -> bool {
        self.ports[i].arrow.is_some()
    }

    pub(super) fn source_closures_enabled(&self) -> bool {
        self.source_closures.is_some()
    }

    // An annotation enables tracking before there is any witness to forward.
    pub(super) fn has_source_closures(&self) -> bool {
        self.source_closures
            .as_ref()
            .is_some_and(|sites| !sites.is_empty())
    }

    pub(super) fn source_closure(&self, occurrence: &Node) -> Option<Node> {
        self.source_closures.as_ref()?.get(occurrence).cloned()
    }

    pub(super) fn record_source_closure(&mut self, occurrence: &Node, producer: &Node) {
        if let Some(witnesses) = &mut self.source_closures {
            witnesses.insert(occurrence.clone(), producer.clone());
        }
    }

    pub(super) fn erase_source_closure(&mut self, occurrence: &Node) {
        if let Some(witnesses) = &mut self.source_closures {
            witnesses.remove(occurrence);
        }
    }

    pub(super) fn source_closure_result_error(
        &self,
        result: Id,
        expression: Node,
    ) -> Option<ProductError> {
        let required = self.ports[result].written_scalar_result?;
        let sites = self.origins.direct_demands.iter().find_map(|(port, site)| {
            (*port == result && site.bound == required)
                .then(|| Box::new((expression.clone(), site.clone())))
        });
        Some(ProductError::ClosureResult(required, sites))
    }

    // Record the already-resolved result cap, not the spelling of a
    // type name or a scalar requirement created by later inference.
    // None permits non-scalar types (including the top type any).
    pub(super) fn written_scalar_result(&mut self, i: Id) -> Option<Bound> {
        let p = &mut self.ports[i];
        if p.annotated() {
            // Range has its own producer/sequence model; this check is
            // restricted to the primitive scalar, unit and empty bounds.
            p.written_scalar_result = p.upper.filter(|bound| !bound.range);
        }
        let cap = p.written_scalar_result;
        if cap.is_some() {
            self.source_closures.get_or_insert_with(Default::default);
        }
        cap
    }

    pub(super) fn is_top(&self, id: Id) -> bool {
        self.ports[id].top()
    }

    pub(super) fn annotate_top(&mut self, id: Id) {
        self.has_top = true;
        self.ports[id].set_top(true);
        self.bound_support.annotate(id);
        self.ports[id].set_annotated(true);
    }

    pub fn callable(&mut self, i: Id) -> Arrow {
        self.ports[i].set_needs_arrow(true);
        self.materialize(i)
    }

    // Reuse the actual parameter ports for repeated variables in a
    // declaration. A one-way flow would allow a fresh, unrelated output.
    pub fn parameter_arrow(&mut self, i: Id, input: Option<Id>, output: Option<Id>) -> Arrow {
        debug_assert!(self.ports[i].arrow.is_none());
        self.ports[i].set_needs_arrow(true);
        let arrow = Arrow {
            input: input.unwrap_or_else(|| self.port()),
            output: output.unwrap_or_else(|| self.port()),
            latent: self.row(),
        };
        self.install_arrow(i, arrow);
        arrow
    }

    fn materialize(&mut self, i: Id) -> Arrow {
        if let Some(a) = self.arrow_at(i) {
            return a;
        }
        let a = Arrow {
            input: self.port(),
            output: self.port(),
            latent: self.row(),
        };
        self.install_arrow(i, a);
        a
    }

    pub fn flow(&mut self, from: Id, to: Id) {
        // T ≤ any needs no shape equation. Evaluation and latent rows
        // still belong to the expression supplying the value.
        if from != to && !self.ports[to].top() {
            self.pending.push_back((from, to));
        }
    }

    pub fn emissions(&self) -> usize {
        self.operations.len()
    }

    // A plain lexical read can neither force a computation nor reopen a
    // stored or recursive signature. No fresh row can escape the read.
    pub(super) fn immediate_locals(&self) -> bool {
        self.locals.is_empty() && self.signatures.is_empty() && self.computations.is_empty()
    }

    #[cfg(test)]
    pub(super) fn argument_state(&self, now: Id) -> [usize; 3] {
        [self.rows.len(), self.rows[now].len(), self.emissions()]
    }

    #[cfg(test)]
    pub(super) fn immediate_argument(&self) {
        routes::observations::application::argument(
            self,
            self.rows.len(),
            self.emissions(),
            false,
            &[],
            None,
        );
    }

    pub fn empty_receiver(&self, row: Id) -> bool {
        self.rows[row].is_empty() && !self.operations.iter().any(|(id, _)| *id == row)
    }

    // A fresh argument sink with no incoming edges, no local emissions
    // and no pending method applications is empty in every solution.
    // Keeping all those sinks as predecessors of a cycle costs a scan
    // per signature, even after SCC condensation.
    pub fn argument(&mut self, row: Id, before: usize, pending: bool) -> Option<Id> {
        #[cfg(test)]
        let incoming = Predecessors::from_slice(&self.rows[row]);
        let arg = if pending
            || !self.rows[row].is_empty()
            || self.operations[before..].iter().any(|(i, _)| *i == row)
        {
            Some(row)
        } else {
            if row + 1 == self.rows.len() {
                self.rows.pop_empty();
            }
            None
        };
        #[cfg(test)]
        routes::observations::application::argument(self, row, before, pending, &incoming, arg);
        arg
    }

    // Record independently opened product demands at the actual
    // source stage, after any argument omission/packing is decided.
    pub fn call_from_source(
        &mut self,
        f: CallTarget,
        x: Id,
        arg: Option<Id>,
        now: Id,
        site: &Node,
    ) -> Id {
        self.call_stage_from_source(f, x, arg, now, site)
            .expect_value()
    }

    pub fn call_stage_from_source(
        &mut self,
        f: CallTarget,
        x: Id,
        arg: Option<Id>,
        now: Id,
        site: &Node,
    ) -> CallTarget {
        if let Some(arrow) = f.arrow(self) {
            self.note_source_product_domain(arrow.input, site);
            if self.ports[arrow.input].arrow.is_some()
                && let Some(supplied) = self.arrow_at(x)
            {
                // Contravariance already carries the supplied
                // callback's domain to the expected callback input.
                // Keep that known demand at the actual lexical call.
                self.note_source_product_domain(supplied.input, site);
            }
        }
        // A supplied callback can have a deferred record demand even
        // when the receiving method has yet to expose its arrow.
        if !self.field_reads.is_empty()
            && self.has_casts()
            && let Some(supplied) = self.supplied_arrow(x)
        {
            self.record_call(supplied.input, Some(site));
        }
        let result = self.apply_stage(f, x, arg, now, Some(site));
        // A staged fold may have received its seed in an earlier
        // graph. Its shape can first appear on the callback domain,
        // once the application and its back edge have both been solved.
        if let Some(cb) = self.arrow_at(x)
            && let Some(next) = self.arrow_at(cb.output)
        {
            self.column_site(site, cb.input, Some(next.input), None);
        }
        result
    }

    fn note_source_product_domain(&mut self, input: Id, site: &Node) {
        if self.declared_record_presence.contains_key(&input) {
            self.note_strict_binding_view(input, site);
        }
        if !self.opened_products.is_empty() {
            self.note_strict_called_product(input, site);
        }
    }

    pub fn call(&mut self, f: Id, x: Id, arg: Option<Id>, now: Id) -> Id {
        self.apply_argument(f.into(), x, arg, now, None)
    }

    pub(super) fn apply_argument(
        &mut self,
        f: CallTarget,
        x: Id,
        arg: Option<Id>,
        now: Id,
        site: Option<&Node>,
    ) -> Id {
        self.apply_stage(f, x, arg, now, site).expect_value()
    }

    pub(super) fn apply_stage(
        &mut self,
        f: CallTarget,
        x: Id,
        arg: Option<Id>,
        now: Id,
        site: Option<&Node>,
    ) -> CallTarget {
        #[cfg(test)]
        let source = routes::observations::application::start(self, f, x, arg, now);
        let a = f.callable(self);
        let checked = match f {
            CallTarget::Value(id) => self.expected_argument(id, x, a.ordinary(), site),
            // A direct opening has no casts or method boundary to settle.
            CallTarget::Direct(_) => Some(x),
        };
        #[cfg(test)]
        let before = source.map(|s| s.call(self, a, checked.unwrap_or(x)));
        if let Some(checked) = checked {
            self.flow(checked, a.input);
        }
        if a.latent == now {
            self.repeated.insert(now);
            if self.computations.contains_key(&a.input) {
                self.self_call(now);
            }
        }
        self.include(a.latent, now);
        // The receiver can be a handler. Preserve the dependency until
        // we know how much of the argument computation it forwards.
        if let Some(arg) = arg {
            if let Some(&action) = self.computations.get(&a.input) {
                self.include(arg, action);
            } else {
                self.consume(arg, a.latent, Permission::Glob, now);
            }
        }
        // Only a live value can be pending, return an empty list,
        // or escape into a contextual cast. A private result is the
        // declaration of the next, already required, application.
        let result = match a.output {
            CallTarget::Direct(_) => a.output,
            CallTarget::Value(out) => {
                let value = self.call_result(out);
                if site.is_some() && checked == Some(x) {
                    self.note_forwarded(a.ordinary(), x, value);
                }
                value.into()
            }
        };
        #[cfg(test)]
        if let Some(before) = before {
            before.finish(self, result);
        }
        if !self.locals.is_empty()
            && let CallTarget::Value(id) = f
            && let Some(mut template) = self.locals.remove(&id)
        {
            let local = Rc::make_mut(&mut template);
            // Reopening a partial application must keep the original
            // lexical callback boundary, without replaying its effects.
            let site = site
                .filter(|_| self.has_casts() && self.supplied_arrow(x).is_some())
                .cloned();
            local.arguments.push((x, arg, site));
            local.applied += 1;
            self.locals.insert(result.expect_value(), template);
        }
        result
    }

    pub fn consume(&mut self, arg: Id, receiver: Id, mask: Permission, to: Id) -> Id {
        let r = self.row();
        self.calls.insert(r, (receiver, mask));
        self.include(arg, r);
        self.include(r, to);
        r
    }

    // Resolving a pending call or method can itself supply the first
    // list witness. Check the obligation on the final graph only.
    pub fn probe(&mut self) -> Self {
        // The cut for a speculative solve has no pending operators.
        let operators = std::mem::take(&mut self.operators);
        let mut snapshot = self.snapshot();
        self.operators = operators;
        snapshot.probing = true;
        snapshot
    }

    // The cut graph and its continuation share only the original shape
    // equations. include_default appends edges without changing the heads.
    // Decline when either prepass can add ports or rewrite that prefix.
    pub(super) fn default_prefix(&self) -> Option<ShapeWork> {
        if self.pending.is_empty()
            || !self.indexed_writes.is_empty()
            || self.has_top
            || self.casts.is_some()
            || !self.operators.is_empty()
            || self.has_nominal_heads()
            || self.mixed_branch_heads()
            || self.has_fixed_product_join_heads()
            || self.has_dense_operations()
        {
            return None;
        }
        self.initial_shapes()
            .prefix(&self.pending)
            .map(ShapeWork::Prefix)
    }

    // A list producer can establish its companion even when a later
    // element demand prevents closure. Keep every original constraint
    // for the next wave, including pending reads and writes.
    pub(super) fn supplied_lists(&self) -> Option<impl Fn(Id) -> bool + use<>> {
        // A method outside a structural join still needs the ordinary
        // complete probe, in particular at a module header cut.
        if self.products.is_empty()
            || self.list_heads.is_empty()
            || (self.elements.is_empty() && self.indexed_writes.is_empty())
            || self.list_joins().next().is_none()
        {
            return None;
        }
        let mut shapes = self.initial_shapes();
        shapes.close_stream(self.pending.iter().copied(), &self.spreads)?;
        let known: PortSet = self
            .list_sites
            .iter()
            .filter_map(|(&id, &provided)| provided.then(|| shapes.representative(id)))
            .collect();
        Some(move |id| shapes.list(id).is_some() && known.contains(&shapes.representative(id)))
    }

    fn initial_shapes(&self) -> shape::Classes {
        let shapes = shape::Classes::seeded(
            self.initial_arrows(),
            &self.products,
            self.list_pairs(),
            &self.variants,
        );
        if self.has_top {
            shapes.with_top_fields(self.ports.iter().map(|p| p.top()), self.option_owner)
        } else {
            shapes
        }
    }

    // None denotes an unsupported skeleton. A scalar contradiction is
    // definitive only after the entire component has been elaborated.
    pub(super) fn solve_inner(&mut self, prefix: Option<&mut ShapeWork>) -> Option<bool> {
        if !self.indexed_writes.is_empty() {
            return self.solve_writes(prefix);
        }
        self.solve_after_writes(prefix)
    }

    fn solve_after_writes(&mut self, prefix: Option<&mut ShapeWork>) -> Option<bool> {
        let compatible = self.casts.is_none() || self.resolve_casts();
        let result = self.solve_constraints(prefix);
        // Keep shape diagnostics. Even when shape comparison itself is
        // unsupported, disjoint closed heads are a definite contradiction.
        if compatible { result } else { Some(false) }
    }

    // Select the writable Index contract from independent evidence.
    // In particular, the key or the receiver can be an alias whose
    // value edges have not yet been decomposed when the write is read.
    fn resolve_writes(&mut self, model: Option<&mut ShapeWork>) -> Option<bool> {
        let mut writes = std::mem::take(&mut self.indexed_writes);
        let mut evidence = self.probe();
        let mut prepared = evidence.prepare_shapes(model);
        if prepared.is_none() && !self.covariant_joins.is_empty() {
            let joins = writes
                .iter()
                .filter_map(|&(_, _, rhs, old, _)| {
                    (old.is_none() && self.branch_join(rhs) && self.free_leaf(rhs)).then_some(rhs)
                })
                .collect();
            if self.separate_write_arms(joins) {
                evidence = self.probe();
                prepared = evidence.prepare_shapes(None);
            }
        }
        let deferred = prepared.is_none() && self.has_top;
        if deferred {
            // A replacement literal may need the destination's any before
            // its elements can share a shape. Discover the receivers without
            // those inputs. The real graph still checks every edge.
            let centers = self.literal_centers();
            if centers.is_empty() {
                return None;
            }
            evidence = self.probe();
            evidence.pending.retain(|(_, to)| !centers.contains(to));
            prepared = evidence.prepare_shapes(None);
        }
        if !prepared? {
            self.product_error = evidence.product_error;
            return Some(false);
        }
        write_wave::force_text(self, &mut evidence, &mut writes);
        // After removing forced text writes, a reduced probe must
        // establish each remaining receiver independently of the RHS.
        if deferred && writes.iter().any(|(id, ..)| !evidence.has_list(*id)) {
            return None;
        }
        if !writes.is_empty() && evidence.has_top && !evidence.propagate_top() {
            return Some(false);
        }
        // A write can supply the first list witness for a separate
        // indexed read. Discover demands without feeding in the RHS.
        let product_reads = if self.elements.is_empty() {
            PortSet::default()
        } else {
            self.product_write_demands(writes.iter().filter_map(|&(center, _, rhs, old, _)| {
                (old.is_none() && evidence.free_leaf(center) && evidence.has_product(rhs))
                    .then_some(center)
            }))
        };
        let choices = self.unresolved_item_choices(
            &evidence,
            writes
                .iter()
                .filter_map(|&(center, _, _, old, _)| old.is_none().then_some(center)),
        );
        for (center, index, rhs, old, module) in writes {
            self.require(index, Bound::scalar(Base::Int));
            // The read/write center is invariant. A plain replacement
            // at a solved top slot contributes no new payload shape.
            if old.is_none()
                && evidence
                    .list_center(center)
                    .is_some_and(|item| evidence.ports[item].top())
            {
                continue;
            }
            let item = old.unwrap_or_else(|| self.port());
            // A plain write contributes a lower bound just like a literal
            // element. Resolve any fields supplied by the destination
            // before the incoming product fixes their physical shape.
            if old.is_none()
                && evidence.has_top
                && evidence
                    .list_center(center)
                    .is_some_and(|id| evidence.projects_top(id))
            {
                self.note_branch_join(item);
            }
            self.write_receiver(center, item, old.is_none());
            // A resolved target can check each structural branch now.
            // Do not let an incompatible arm hide behind the other one.
            if old.is_none()
                && !evidence.free_leaf(center)
                && self.branch_join(rhs)
                && let Some(arms) = self.product_bounds.get(&rhs).cloned()
            {
                for arm in arms {
                    let checked = self.in_module(module, |g| g.expected(arm, item));
                    self.flow(checked, item);
                }
                continue;
            }
            let checked = self.in_module(module, |g| g.expected(rhs, item));
            if old.is_none()
                && evidence
                    .list_center(center)
                    .is_some_and(|id| choices.contains(&id))
                && (evidence.has_product(rhs)
                    || evidence.has_list(rhs)
                    || evidence.has_variant(rhs))
            {
                self.structure_bound(item, checked);
                continue;
            }
            // A product written to an open receiver is a lower bound.
            // Equating its shape with an unknown input would drop its
            // field types and fix the layout before a caller supplies any.
            let read_tuple = evidence.list_center(center).is_some_and(|id| {
                evidence.products.get(&id).is_some_and(|xs| {
                    product::tuple(xs)
                        && xs.values().all(|&v| {
                            let p = &evidence.ports[v];
                            evidence.leaf(v)
                                && !p.annotated()
                                && !p.top()
                                && p.upper.is_none()
                                && p.lower == Bound::NEVER
                        })
                }) && !evidence.provided.contains(&id)
                    && self.has_product(rhs)
            });
            if old.is_none()
                && evidence.has_product(rhs)
                && (evidence.free_leaf(center) || read_tuple)
            {
                self.write_product(
                    &evidence,
                    item,
                    checked,
                    read_tuple || product_reads.contains(&center),
                );
            } else if old.is_none() && evidence.has_list(rhs) && evidence.free_leaf(center) {
                // A sequence also supplies a structural lower bound. Its
                // caller may store the whole value in an any element.
                self.structure_bound(item, checked);
            } else {
                self.flow(checked, item);
            }
        }
        Some(true)
    }

    fn solve_constraints(&mut self, prefix: Option<&mut ShapeWork>) -> Option<bool> {
        // A text read adds an opaque constructor. Close it with all
        // its consumers, before expanding the structural model.
        let prefix = if self.resolve_characters() {
            None
        } else {
            prefix
        };
        // FamilyChannels.snapshot_exact. Only a possible value link
        // can require structural replay. Row routing still runs.
        let original = self.family_shapes().then(|| self.snapshot());
        if !self.prepare_shapes(prefix)? {
            return Some(false);
        }
        if self.families.is_some() {
            self.route_rows();
            let links = self.route_families();
            if links.iter().any(|&(s, t)| !self.leaf(s) || !self.leaf(t)) {
                *self = original?;
                for &(s, t) in &links {
                    self.flow(s, t);
                }
                if !self.prepare_shapes(None)? {
                    return Some(false);
                }
                self.route_rows();
                if self.route_families() != links {
                    return None;
                }
            } else {
                for (s, t) in links {
                    if s != t {
                        self.before.push(t, s);
                    }
                }
            }
        }
        self.finish_values()
    }

    fn prepare_shapes(&mut self, prefix: Option<&mut ShapeWork>) -> Option<bool> {
        let prefix = if self.meet_option_inputs() {
            None
        } else {
            prefix
        };
        if self.has_top {
            self.resolve_top_joins();
        }
        let mut width = width::Width::new(self);
        if !self.align_products(&mut width, prefix)? {
            return Some(false);
        }
        Some(width.finish(self))
    }

    fn resolve_dictionaries(&mut self) -> Option<bool> {
        self.resolve_text_indices();
        // Opaque character results add structural edges after the
        // first alignment. Publish those before solving more demands.
        if !self.pending.is_empty() && !self.prepare_shapes(None)? {
            return Some(false);
        }
        let sent = self.operations.len();
        let mut divisions = divisions::Plan::new(self);
        loop {
            // Selection consumes the demand. Check both dictionary inputs
            // before each wave, including edges added by earlier answers.
            if self.has_top && !self.propagate_top() {
                return Some(false);
            }
            match self.discharge_projections(&mut divisions)? {
                projections::Discharge::Stable => break,
                projections::Discharge::Conflict => return Some(false),
                projections::Discharge::Changed => (),
            }
            if !self.pending.is_empty() && !self.prepare_shapes(None)? {
                return Some(false);
            }
        }
        divisions.finish(self);
        if self.families.is_some() && self.operations.len() != sent {
            // Family constraints may have fixed a dictionary key after
            // the first pass. Closed associated rows have no payload ports.
            self.propagate();
        }
        Some(true)
    }

    // Only a producer supplies evidence against a later scalar cap.
    // A tuple projection or the head copied by alignment is a demand.
    fn structured_value(&self, id: Id) -> bool {
        self.provided.contains(&id)
            || self.enum_sites.get(&id) == Some(&true)
            || self.list_sites.get(&id) == Some(&true)
    }

    pub(super) fn finish_values(&mut self) -> Option<bool> {
        self.finish_values_from(UpperDelta::default())
    }

    fn finish_values_from(&mut self, mut initial: UpperDelta) -> Option<bool> {
        debug_assert!(
            initial.0.is_none()
                || (self.elements.is_empty()
                    && self.operators.is_empty()
                    && self.comparisons.is_empty()
                    && self.role_slots.is_none())
        );
        self.settle_projections();
        let mut init = self.initializer;
        let mut upper = loop {
            if !self.resolve_dictionaries()? {
                return Some(false);
            }
            let remaining = self.elements.len();
            if !self.resolve_scalar_elements()? {
                return Some(false);
            }
            // A range traversal can supply the first fixed key for a
            // later dictionary. Retry only after consuming a demand.
            if !self.elements.is_empty() && self.elements.len() < remaining {
                continue;
            }
            // A binding can acquire its arrow only after calls are connected.
            // Its remaining parameters are as open as a declared function's.
            if let Some(root) = init
                && self.is_arrow(root)
            {
                self.projections.push(root);
                init = None;
            }
            // The operator solver can close a division behind a cycle
            // of invariant list aliases that the acyclic wave left open.
            let pending = self.operators.len();
            let mut upper = std::mem::take(&mut initial);
            if !self.resolve_operators(&mut upper)? {
                return Some(false);
            }
            if self.elements.is_empty() || self.operators.len() >= pending {
                break upper;
            }
        };
        // Quantified variables can acquire new equalities in check_locals.
        if !self.quantified.is_empty() {
            upper = UpperDelta::default();
        }
        if !self.check_locals() {
            return Some(false);
        }
        // A selected Debug dictionary cannot turn into a field lookup
        // after specialization. Structural output inside a constructor
        // (§7.6) does not declare a dictionary for the record itself.
        for &(receiver, role) in &self.displays {
            if role == Formatting::Debug
                && (self.is_arrow(receiver)
                    || self
                        .products
                        .get(&receiver)
                        .is_some_and(|fields| !product::tuple(fields))
                    || self.has_variant(receiver) && !self.constructor_value(receiver))
            {
                return Some(false);
            }
        }
        let ok = self.solve_bounds(upper)? && self.numeric_elements();
        // Another default may have introduced a demand since the cut.
        if ok && self.product_bounds.keys().any(|&to| !self.free_leaf(to)) {
            // A later annotation can constrain a payload after the
            // structural alternative was detached as a lower bound.
            // An actual constructor cannot supply a scalar receiver.
            let conflict = self.product_bounds.iter().any(|(&to, sources)| {
                self.ports[to].upper.is_some_and(|b| !b.range)
                    && sources.iter().any(|&from| self.structured_value(from))
            });
            #[cfg(test)]
            width::disjoint::supplies(self, conflict);
            if conflict {
                return Some(false);
            }
            return None;
        }
        Some(ok)
    }

    // Function headers can point to earlier stages and scalar leaves.
    // If no equation touches an arrow, unification only joins leaves
    // and cannot introduce a cycle or emit child equations. A bound on
    // an arrow still needs the structural conflict diagnostic.
    fn only_scalar_edges(&self) -> bool {
        if self.has_structured_bounds() || !self.spreads.is_empty() {
            return false;
        }
        for &(i, a) in self.arrows.iter() {
            let p = &self.ports[i];
            if a.input >= i || a.output >= i || p.upper.is_some() || p.lower != Bound::NEVER {
                return false;
            }
        }
        (self.arrows.is_empty() && !self.has_direct())
            || (self.containers.is_empty()
                && self
                    .pending
                    .iter()
                    .all(|&(s, t)| self.ports[s].arrow.is_none() && self.ports[t].arrow.is_none()))
    }

    fn align_products(
        &mut self,
        width: &mut width::Width,
        prefix: Option<&mut ShapeWork>,
    ) -> Option<bool> {
        self.align_with_cut(width, prefix, None)
    }

    // Resolving a list read can expose a previously hidden product
    // conflict. Retain its directed edge for the ordinary witness walk.
    fn shape_demands(&mut self, partial: &mut shape::Classes) -> width::Demands {
        partial.compress();
        if self.collection_conflict(partial, None)
            || self.tuple_join_conflict(partial)
            || self.local_conflict()
        {
            return width::Demands::Conflict;
        }
        // Prefer a directed mismatch, with its source location, to
        // a conflict inferred only from the shared sequence center.
        let demands = self.product_demands(None);
        if demands.conflict() || self.sequence_join_conflict(partial) {
            width::Demands::Conflict
        } else {
            demands
        }
    }

    fn align_with_cut(
        &mut self,
        width: &mut width::Width,
        prefix: Option<&mut ShapeWork>,
        mut cut: Option<&mut default_shapes::Cut>,
    ) -> Option<bool> {
        // include_default can introduce new structural bounds between
        // the cut and the continuation. Sharing their sequence fields
        // may add ports beyond the cached shape table.
        let prefix = prefix.filter(|_| !self.deferred_sequences());
        if prefix.is_none() && self.only_scalar_edges() {
            if let Some(info) = cut {
                info.observe_scalar(self);
            }
            if !self.pending.is_empty() {
                self.before.prepare(self.ports.len());
            }
            let mut incoming = Incoming::new(self.ports.len());
            for (s, t) in self.pending.drain(..) {
                if incoming.insert(s, t) {
                    self.before.push(t, s);
                }
            }
            return Some(true);
        }
        let mut fresh;
        let plan = if let Some(work) = prefix {
            work
        } else {
            fresh = ShapeWork::plan(self);
            &mut fresh
        };
        match plan {
            ShapeWork::Closed(model) => {
                if let Some(info) = cut.as_deref_mut() {
                    info.common_model = true;
                }
                let shapes = model.install(self);
                self.expand_shapes(width, shapes, cut)
            }
            ShapeWork::Prefix(start) => self.align_separate(width, Some(start), cut),
            ShapeWork::BeforeWrites(_) => unreachable!("index cut not discharged"),
            ShapeWork::Separate => self.align_separate(width, None, cut),
        }
    }

    // Keep alternative sources apart when a common constructor model
    // cannot certify all the picks. Retain the ordered conflict walk.
    fn align_separate(
        &mut self,
        width: &mut width::Width,
        prefix: Option<&mut shape::Prefix>,
        cut: Option<&mut default_shapes::Cut>,
    ) -> Option<bool> {
        self.split_join_bounds();
        self.split_fixed_product_joins();
        if !self.prepare_dense() {
            return Some(false);
        }
        // Eq can reconnect a previously separated bound. Record only
        // streams on which neither join pass separated any input.
        let cut = cut.filter(|_| self.product_bounds.is_empty());
        let mut operators = self.split_operator_bounds()?;
        if matches!(operators, operators::OperatorShapes::Conflict) {
            return Some(false);
        }
        let mut fresh;
        let shapes = if let Some(prefix) = prefix {
            prefix.resume(&self.pending, &self.spreads)
        } else if let operators::OperatorShapes::Closed(shapes) = &mut operators {
            Ok(shapes)
        } else {
            fresh = self.initial_shapes();
            match fresh.close_stream(self.pending.iter().copied(), &self.spreads) {
                Some(()) => Ok(&mut fresh),
                None => Err(&mut fresh),
            }
        };
        let mut retry;
        let shapes = match shapes {
            Ok(shapes) => shapes,
            Err(partial) => {
                let demands = self.shape_demands(partial);
                if demands.conflict() {
                    return Some(false);
                }
                self.narrow_disjoint_inputs(demands)?;
                retry = self.initial_shapes();
                retry.close_stream(self.pending.iter().copied(), &self.spreads)?;
                &mut retry
            }
        };
        // Disjoint inputs can have lost their outgoing edges in either
        // closure above. Check before element resolution appends new ones.
        let cut = cut.filter(|c| c.initial == self.pending.len());
        if self.resolve_elements(shapes).is_none() {
            if shapes.len() != self.ports.len() {
                return None;
            }
            return self.shape_demands(shapes).conflict().then_some(false);
        }
        self.expand_shapes(width, shapes, cut)
    }

    fn expand_shapes(
        &mut self,
        width: &mut width::Width,
        shapes: &shape::Classes,
        cut: Option<&mut default_shapes::Cut>,
    ) -> Option<bool> {
        if let Some(cut) = cut {
            cut.observe(self, shapes);
        }
        // ListFlow.forced. Once an independent witness fixes + as
        // append, both transfers share the result's invariant center.
        self.operators.retain(|&(_, out, op)| {
            if op == Arithmetic::Add && shapes.list(out).is_some() {
                self.list_sites.entry(out).or_insert(false);
                self.containers.insert(out, Container::List);
                false
            } else {
                true
            }
        });
        // The original ports already index the closed skeleton. Only the
        // appended ports need a mapping to the child they materialize.
        debug_assert_eq!(self.ports.len(), shapes.len());
        let mut expanded = Expansion::new(self, shapes);
        if !self.spreads.is_empty() {
            width.spreads(self, shapes, &mut expanded.ports)?;
        }
        let mut incoming = Incoming::new(self.ports.len());
        if !self.pending.is_empty() {
            self.before.prepare(self.ports.len());
        }
        let mut centers = lists::Centers::default();
        let mut sequence_edges = self.needs_family_edges().then(Vec::new);
        let mut enum_sources = PortMap::<smallvec::SmallVec<[Id; 2]>>::default();
        let mut reference_payloads = PortSet::default();
        while let Some((s, t)) = self.pending.pop_front() {
            if !incoming.insert(s, t) {
                continue;
            }
            let source = if s < shapes.len() {
                s
            } else {
                expanded.ports[s - shapes.len()]
            };
            use shape::Shape;
            match shapes.head(source) {
                Shape::Arrow(input, output) => {
                    for v in [s, t] {
                        if self.ports[v].arrow.is_none() {
                            // A shared shape can expand exponentially. This is
                            // an optional finite-tree projection, like exports.
                            if expanded.charged() > TREE_LIMIT {
                                return None;
                            }
                            let fresh = self.materialize(v);
                            expanded.ports.extend([input, output]);
                            // Keep the same invariant as variant() when an
                            // alias acquires its reference shape through flow.
                            if reference_payloads.remove(&v) {
                                self.flow(fresh.input, fresh.output);
                                self.flow(fresh.output, fresh.input);
                            }
                        }
                    }
                    let a = self.arrow_at(s)?;
                    let b = self.arrow_at(t)?;
                    self.flow(b.input, a.input);
                    self.flow(a.output, b.output);
                    self.forward(a.latent, b.latent);
                }
                Shape::List(element) => {
                    if let Some(edges) = &mut sequence_edges {
                        edges.push((s, t));
                    }
                    centers.align(self, s, t, element, &mut expanded)?;
                }
                Shape::Variant((head, item)) => {
                    // A closed nominal payload can flow unchanged. The target
                    // still has its own nominal site. Never copy an open
                    // payload or share its directional bounds.
                    if self.closed_nominals.contains(&s) && !self.has_variant(t) {
                        self.insert_variant(t, self.variants[&s].clone());
                        self.closed_nominals.insert(t);
                    }
                    let mut payload = |i| {
                        if let Some(&(_, child)) = self.variants.get(&i) {
                            return Some(child);
                        }
                        if expanded.charged() >= TREE_LIMIT {
                            return None;
                        }
                        let child = self.port();
                        expanded.ports.push(*item);
                        if head.owner == Nominal::Reference {
                            reference_payloads.insert(child);
                        }
                        self.insert_variant(i, (head.clone(), child));
                        Some(child)
                    };
                    let from = payload(s)?;
                    let to = payload(t)?;
                    // Only an undecided site can inherit a downstream demand.
                    if !self.enum_sites.contains_key(&s) {
                        enum_sources.entry(t).or_default().push(s);
                    }
                    self.flow(from, to);
                }
                Shape::Product(fields) => {
                    width.align(self, s, t, fields, &mut expanded)?;
                }
                Shape::Unknown => self.before.push(t, s),
                Shape::Conflict => return None,
            }
        }
        debug_assert_eq!(self.ports.len(), shapes.len() + expanded.ports.len());
        if !centers.finish(self) {
            return Some(false);
        }
        self.equality_sites(shapes);
        // Reject concrete shape conflicts in this fragment. An arbitrary
        // unknown value still accepts any lower, including an arrow.
        // Only existence matters here. Visit the materialized heads
        // directly instead of probing three maps per bounded scalar.
        // Keep the original edge order for the diagnostic walk.
        let bounded = |p: &Port| p.lower != Bound::default() || p.upper.is_some();
        let (scratch, witness) = if self.arrows.iter().any(|&(i, _)| bounded(&self.ports[i]))
            || self
                .products
                .keys()
                .chain(self.list_heads.values())
                .chain(self.variants.keys())
                .any(|&i| bounded(&self.ports[i]))
        {
            // The diagnostic below still needs the original order.
            (Vec::new(), Some(incoming))
        } else {
            (incoming.into_scratch(), None)
        };
        debug_assert_eq!(sequence_edges.is_some(), self.needs_family_edges());
        if let Some(edges) = sequence_edges
            && !self.resolve_families(edges, scratch)
        {
            return Some(false);
        }
        // An input is forced to be an enum only by a demand downstream.
        // A sibling alternative sharing its shape supplies no such proof.
        if !enum_sources.is_empty() {
            let mut work: Vec<_> = self
                .enum_sites
                .iter()
                .filter_map(|(&id, &provided)| (!provided).then_some(id))
                .collect();
            while let Some(to) = work.pop() {
                for from in enum_sources.remove(&to).into_iter().flatten() {
                    if let std::collections::hash_map::Entry::Vacant(e) =
                        self.enum_sites.entry(from)
                    {
                        e.insert(false);
                        work.push(from);
                    }
                }
            }
        }
        if let Some(incoming) = witness {
            // A further curried stage cannot fit a written terminal
            // scalar. An explicit any has no scalar upper bound.
            return (self.binding_arrows.iter().any(|&(_, result)| {
                let port = &self.ports[result];
                port.upper.is_some() && port.arrow.is_some()
            }) || self.product_demands(Some(incoming)).conflict()
                || self.collection_conflict(shapes, Some(&expanded.ports)))
            .then_some(false);
        }
        Some(true)
    }

    pub fn variant(&mut self, head: Head, item: Id, provided: bool) -> Id {
        let id = self.port();
        if head.owner == Nominal::Reference {
            // Reopening a projected run field creates two ports. They
            // represent the same cell across reads and writes (§4.6).
            let a = self.arrow_at(item).expect("reference shape");
            self.flow(a.input, a.output);
            self.flow(a.output, a.input);
        }
        if provided
            && matches!(head.owner, Nominal::Projected(_))
            && let Some(layout) = &head.layout
            && self.closed_product(item)
            && let Some(args) = self.products.get(&item)
            && args.len() == layout.arity
            && args
                .iter()
                .enumerate()
                .all(|(i, (key, id))| *key == Field::Index(i) && self.closed_nominals.contains(id))
        {
            self.closed_nominals.insert(id);
        }
        self.insert_variant(id, (head, item));
        self.enum_sites.insert(id, provided);
        id
    }

    // Reading a stored field supplies a value of the declared nominal
    // type. Its producer was checked when the record was constructed.
    pub(super) fn supply_field(&mut self, id: Id) {
        if let Some(site) = self.enum_sites.get_mut(&id) {
            *site = true;
        }
    }

    // Closed structural variants carry a table of payload consumers.
    pub(super) fn symbol_payloads(&self, id: Id) -> Option<Product<Id>> {
        let (head, item) = self.variants.get(&id)?;
        if head.owner != Nominal::Symbols {
            return None;
        }
        self.products
            .get(&self.arrow_input(*item)?)?
            .iter()
            .map(|(key, &arrow)| Some((key.clone(), self.arrow_input(arrow)?)))
            .collect()
    }

    fn enum_demand(&self, id: Id) -> bool {
        self.enum_sites.get(&id) == Some(&false)
            && self.variants.get(&id).is_some_and(|(head, _)| {
                matches!(head.owner, Nominal::Enum(_) | Nominal::MultiEnum(_))
            })
    }

    pub fn annotate_variant(&mut self, id: Id, head: Head, item: Id) {
        if matches!(head.owner, Nominal::Enum(_) | Nominal::MultiEnum(_)) {
            self.declared_variants.insert(id);
        }
        self.insert_variant(id, (head, item));
        self.enum_sites.insert(id, false);
    }

    pub fn enum_bound(&mut self, id: Id, head: Head, bound: Bound) {
        // §4.2. The payload is checked against the annotation and
        // exported at that type, even for a nullary alternative.
        let item = self.port();
        self.annotate(item, bound);
        self.annotate_variant(id, head, item);
    }

    // A positive top absorbs every other branch of a join. Propagate it
    // through solved value edges before selecting dictionaries. A closed
    // top cannot acquire an indexed view or an inferred role parameter.
    fn propagate_top(&mut self) -> bool {
        let next = representations::transpose(self);
        let mut work: Vec<_> = self
            .ports
            .iter()
            .enumerate()
            .filter_map(|(id, p)| p.top().then_some(id))
            .collect();
        while let Some(id) = work.pop() {
            if !self.free_leaf(id) {
                return false;
            }
            for &to in &next[id] {
                if !self.ports[to].top() {
                    self.ports[to].set_top(true);
                    self.bound_support.supply(to);
                    work.push(to);
                }
            }
        }
        let top = |id: Id| self.ports[id].top();
        !self.operators.iter().any(|&(id, ..)| top(id))
            && !self.comparisons.iter().any(|&(a, b, _)| top(a) || top(b))
            && !self.displays.iter().any(|&(id, _)| top(id))
            && !self
                .elements
                .iter()
                .any(|(id, key, _)| top(*id) || key.as_ref().is_some_and(|k| top(k.port)))
    }

    fn solve_bounds(&mut self, upper: UpperDelta) -> Option<bool> {
        upper.finish(self);
        if self.families.is_none() {
            self.route_rows();
        }
        self.check_bounds()
    }

    fn route_rows(&mut self) {
        // §3b.3. Choosing a function by a default always permits
        // immediate argument evaluation. Add a strict alternative at
        // the default's own output, not on the function's declaration.
        let ports = std::mem::take(&mut self.default_thunks);
        #[cfg(test)]
        let base = self.rows.len();
        for &port in &ports {
            if let Some(thunk) = self.arrow_at(port)
                && let Some(a) = self.arrow_at(thunk.output)
            {
                let strict = self.row();
                self.forward(strict, a.latent);
            }
        }
        #[cfg(test)]
        if !ports.is_empty() {
            computation::observations::defaults(self, &ports, base);
        }
        self.forward_callback_grants();
        self.split_receivers();
        self.forward_arguments();
        self.resolve_consumers();
        self.restrict_callback_filters();
        // A cut introduced for a default is not a protection boundary.
        // Reconstruct its visibility after opening a scheme too, so a
        // surrounding catch can subtract the fallback's requests.
        if !self.defaults.is_empty() {
            let mut internal = Vec::new();
            self.interface(self.defaults.iter().map(|d| d.to), |i, pos| {
                if pos && let Some(a) = self.arrow_at(i) {
                    internal.push(a.latent);
                }
            });
            for latent in internal {
                self.grants.insert(
                    latent,
                    Grant {
                        permission: Permission::Glob,
                        ..Grant::default()
                    },
                );
            }
        }
        self.propagate();
        // A guard can resume its arm's k after a junction offer.
        // Mark replayed stages before deduplicating uses of k.
        self.replay_conditions();
        self.resolve_shots();
        self.resolve_visits();
    }

    fn check_bounds(&mut self) -> Option<bool> {
        if !self.check_row_scopes()
            || self
                .pure_rows
                .iter()
                .any(|&r| !self.visible(r).is_empty() || !self.covered(r, &[]))
        {
            self.undeclared = self.undeclared_effect();
            return Some(false);
        }
        #[cfg(test)]
        self.assert_support();
        let failure = self.opposed_ports().find_map(|(id, p)| {
            ((p.top() && p.upper.is_some()) || !p.accepts_lower()).then_some(id)
        });
        if let Some(id) = failure {
            self.failed_bound = self.bound_failure(id);
            if self.ports[id].list_pin() {
                self.product_error = Some(ProductError::Type);
            }
            return Some(false);
        }
        if !self.decision_only {
            self.trace_demands();
        }
        for i in self.bound_support.annotations(self.ports.len()) {
            if self.ports[i].annotated() {
                // Annotations.models. All producers already received
                // the cap. Project the converted value, keeping the
                // signed row graph and the producers' checks intact.
                self.before.truncate(i, 0);
            }
        }
        Some(true)
    }
}
mod arrays;
mod casts;
#[cfg(test)]
mod certificate;
mod closures;
pub(super) use closures::CaptureOwner;
mod columns;
mod computation;
mod divisions;
mod equality;
mod exposure;
mod families;
mod folds;
mod indexed;
mod joins;
pub(in super::super) use columns::{ColumnPlan, PortableColumns};
mod lists;
mod local;
mod operators;
mod packed;
mod plans;
mod prerequisites;
pub(super) mod representations;
pub(super) use packed::Packed;
mod project;
mod projections;
mod replay;
mod routes;
pub(super) mod shared;
mod shots;
mod signature;
#[cfg(test)]
pub(super) mod source_probe;
mod stages;
pub(super) use shots::ClausePath;
mod frontier;
mod upper;
mod upper_delta;
mod write_bounds;
mod write_wave;
use upper_delta::UpperDelta;
#[cfg(test)]
mod upper_probe;
#[cfg(test)]
use upper_probe::weak as weak_probe;
mod weak_displays;
mod width;
use width::Expansion;

// SccProjection.Sweep.Bitset.mark_insert. Keep membership independent
// of traversal order. High indices stay sparse in a module-wide graph.
#[derive(Default)]
struct VisitMarks {
    low: u64,
    high: PortSet,
}

impl VisitMarks {
    fn insert(&mut self, i: Id) -> bool {
        if i < u64::BITS as usize {
            let prior = self.low;
            self.low |= 1_u64 << i;
            self.low != prior
        } else {
            self.high.insert(i)
        }
    }
}

fn visit<'a>(start: Id, before: impl Fn(Id) -> &'a [Id], mut add: impl FnMut(Id)) {
    if before(start).is_empty() {
        add(start);
        return;
    }
    let mut seen = VisitMarks::default();
    let mut todo: ExpandedPorts = smallvec::smallvec![start];
    while let Some(i) = todo.pop() {
        if seen.insert(i) {
            add(i);
            todo.extend_from_slice(before(i));
        }
    }
}

#[cfg(test)]
mod alignment_tests {
    use super::*;

    #[test]
    fn sparse_walk_preserves_the_order_across_word_and_stack_boundaries() {
        let mut edges = vec![vec![]; 132];
        edges[0] = vec![65, 1, 63, 129, 64, 0, 64, 128];
        edges[63] = vec![127, 128, 63];
        edges[64] = vec![1, 65, 63];
        edges[65] = vec![64, 1];
        edges[127] = vec![0, 127];
        edges[128] = vec![129, 63];
        edges[129] = vec![64, 130];
        for start in 0..edges.len() {
            let mut seen = HashSet::new();
            let mut expected = Vec::new();
            let mut work = vec![start];
            while let Some(i) = work.pop() {
                if seen.insert(i) {
                    expected.push(i);
                    work.extend_from_slice(&edges[i]);
                }
            }
            let mut actual = Vec::new();
            visit(start, |i| &edges[i], |i| actual.push(i));
            assert_eq!(actual, expected);
        }
    }

    #[test]
    fn shared_arrows_keep_both_polarities_in_discovery_order() {
        for padding in [0, 30, 31, 64] {
            let mut g = Graph::default();
            for _ in 0..padding {
                g.port();
            }
            let x = g.port();
            let row = g.row();
            let f = g.arrow(x, x, row);
            let root = g.arrow(f, f, row);
            let mut visits = Vec::new();
            g.interface([f, root, f, root, root], |i, pos| visits.push((i, pos)));
            assert_eq!(
                visits,
                [(root, true), (f, true), (x, true), (x, false), (f, false)]
            );
        }
    }

    #[test]
    fn join_membership_follows_the_snapshot_and_expires_with_its_ports() {
        let mut buffers = Buffers::default();
        buffers.use_for(Graph::default(), |g| {
            let a = g.port();
            let b = g.port();
            g.note_branch_join(b);
            g.note_branch_join(b);
            let mut old = g.snapshot();
            g.note_branch_join(a);
            let c = old.port();
            old.note_branch_join(c);
            assert!(g.branch_join(a) && g.branch_join(b));
            assert!(!old.branch_join(a) && old.branch_join(b) && old.branch_join(c));
            assert_eq!(g.covariant_joins.len(), 2);
            assert_eq!(old.covariant_joins.len(), 2);
        });
        buffers.use_for(Graph::default(), |g| {
            for _ in 0..3 {
                let port = g.port();
                assert!(!g.branch_join(port));
            }
        });
    }

    #[test]
    fn even_a_suspended_component_returns_empty_buffers() {
        let mut buffers = Buffers::default();
        let suspended: Option<()> = buffers.use_for(Graph::default(), |g| {
            let first = g.literal(Bound::scalar(Base::Float));
            let row = g.row();
            for _ in 0..8 {
                let next = g.port();
                g.flow(next, first);
                let other = g.row();
                g.include(other, row);
                g.include(row, other);
            }
            None
        });
        assert!(suspended.is_none());
        let ports = buffers.ports.as_ptr();
        let rows = buffers.rows.as_ptr();
        let queue = buffers.pending.capacity();
        assert!(queue >= 8 && buffers.pending.is_empty());
        assert!(buffers.ports.is_empty() && buffers.rows.is_empty());
        assert!(buffers.ports.capacity() >= 9 && buffers.rows.capacity() >= 9);
        buffers.use_for(Graph::default(), |g| {
            assert_eq!(g.port(), 0);
            assert_eq!(g.row(), 0);
            assert_eq!(g.ports.as_ptr(), ports);
            assert_eq!(g.rows.as_ptr(), rows);
            assert_eq!(g.pending.capacity(), queue);
            assert!(g.pending.is_empty());
            assert_eq!(g.ports[0].lower, Bound::default());
            assert!(g.before[0].is_empty() && g.rows[0].is_empty());
        });
    }

    #[test]
    fn expanding_a_record_callback_keeps_its_domain_and_row_direction() {
        let mut g = Graph::default();
        let item = g.port();
        let input = g.list(item, false);
        let output = g.port();
        let latent = g.row();
        let callback = g.arrow(input, output, latent);
        let record = g.port();
        let key = Field::Name("callback".into());
        g.product(record, [(key.clone(), callback)].into(), true);
        let alias = g.port();
        g.flow(record, alias);

        let mut prefix = g.default_prefix().unwrap();
        assert_eq!(g.prepare_shapes(Some(&mut prefix)), Some(true));
        let actual = g.arrow_at(g.products[&alias][&key]).unwrap();
        assert_ne!(actual.input, input);
        assert_eq!(g.list_center(actual.input).unwrap(), item);
        assert_eq!(&g.before[actual.output], [output]);
        assert_ne!(actual.latent, latent);
        assert_eq!(&g.rows[actual.latent], [latent]);
        assert!(g.rows[latent].is_empty());
    }

    #[test]
    fn an_empty_record_demand_travels_through_aliases_without_demanding_their_fields() {
        let mut g = Graph::default();
        let field = g.port();
        let source = g.port();
        let alias = g.port();
        let demand = g.port();
        let key = Field::Name("extra".into());
        g.product(source, [(key.clone(), field)].into(), true);
        g.product(demand, Product::new(), false);
        g.flow(source, alias);
        g.flow(alias, demand);
        assert_eq!(g.prepare_shapes(None), Some(true));
        assert_eq!(g.accepts_empty(source), Some(true));
        assert_eq!(g.accepts_empty(alias), Some(true));
        assert_eq!(g.accepts_empty(field), None);
        assert!(!g.requires(source, &key));
        assert!(g.products[&source].contains_key(&key));
    }

    #[test]
    fn only_the_arrow_result_equation_reveals_the_enum_at_the_join() {
        let mut g = Graph::default();
        let item = g.port();
        let variant = g.variant(
            Head {
                owner: Nominal::Enum(0),
                name: "choice".into(),
                layout: None,
            },
            item,
            true,
        );
        let input = g.port();
        let row = g.row();
        let producer = g.arrow(input, variant, row);
        let alias = g.port();
        let receiver = g.arrow(input, alias, row);
        let scalar = g.literal(Bound::scalar(Base::Int));
        let output = g.port();
        g.flow(alias, output);
        g.flow(scalar, output);

        // An appended edge may change how earlier joins split.
        assert!(g.default_prefix().is_none());
        // A declaration elsewhere in the graph does not affect the join.
        let mut unrelated = g.clone();
        unrelated.split_join_bounds();
        assert_eq!(unrelated.pending, g.pending);
        assert!(unrelated.product_bounds.is_empty());

        g.flow(producer, receiver);
        g.split_join_bounds();
        assert_eq!(g.product_bounds[&output], [alias]);
        assert_eq!(g.pending, [(scalar, output), (producer, receiver)]);
    }

    #[test]
    fn retained_operator_edges_preserve_class_equality_after_field_and_list_equations() {
        // Two product fields generate a child equation *after* the
        // initial edges. Compare every directed graph on four leaves,
        // including aliases of both operator receivers.
        let mut initial = Graph::default();
        for _ in 0..5 {
            initial.port();
        }
        let list = initial.list(4, true);
        let left = initial.port();
        let right = initial.port();
        let key = Field::Name("x".into());
        initial.product(left, [(key.clone(), 0)].into(), true);
        initial.product(right, [(key, 1)].into(), false);
        initial.flow(left, right);
        initial.request(2, 2, Arithmetic::Add);
        initial.request(3, 3, Arithmetic::Eq);
        initial.flow(left, 2);
        let pairs: Vec<_> = (0..4)
            .flat_map(|s| (0..4).filter(move |&t| t != s).map(move |t| (s, t)))
            .collect();
        for mask in 0..1 << pairs.len() {
            let mut g = initial.clone();
            for (i, &(s, t)) in pairs.iter().enumerate() {
                if mask & (1 << i) != 0 {
                    g.flow(s, t);
                }
            }
            let operators::OperatorShapes::Closed(mut reused) = g.split_operator_bounds().unwrap()
            else {
                panic!("expected leaf equations for mask {mask}");
            };
            assert_eq!(g.product_bounds[&2], [left]);
            let mut full = g.initial_shapes();
            full.close_stream(g.pending.iter().copied(), &g.spreads)
                .unwrap();
            let check = |a: &shape::Classes, b: &shape::Classes| {
                for i in 0..a.len() {
                    assert_eq!(a.product(i), b.product(i));
                    assert_eq!(a.list(i), b.list(i));
                    for j in 0..i {
                        assert_eq!(
                            a.representative(i) == a.representative(j),
                            b.representative(i) == b.representative(j),
                            "mask {mask}, {i}, {j}"
                        );
                    }
                }
            };
            check(&reused, &full);
            // A later indexing equation can give a former leaf a head.
            for c in [&mut reused, &mut full] {
                c.close([(2, list)].into(), &g.spreads).unwrap();
            }
            check(&reused, &full);
        }
    }

    #[test]
    fn structured_operands_and_fixed_any_fields_rebuild_operator_shapes() {
        use operators::OperatorShapes;
        for op in [Arithmetic::Add, Arithmetic::Eq] {
            let mut g = Graph::default();
            let a = g.port();
            let b = g.port();
            let receiver = g.port();
            let xs = g.list(a, true);
            let record = g.port();
            g.product(record, [(Field::Name("x".into()), a)].into(), true);
            g.request(receiver, receiver, op);
            g.flow(b, receiver);
            let mut top = g.clone();
            top.annotate_top(a);
            assert!(matches!(
                top.split_operator_bounds(),
                Some(OperatorShapes::Rebuild)
            ));
            // The first operand is still a leaf when we reach the list.
            // A partial union must never escape the failed attempt.
            g.flow(xs, receiver);
            assert!(matches!(
                g.split_operator_bounds(),
                Some(OperatorShapes::Rebuild)
            ));
            let mut full = g.initial_shapes();
            full.close_stream(g.pending.iter().copied(), &g.spreads)
                .unwrap();
            assert_eq!(full.list(b), Some(a));
        }
    }

    #[test]
    fn a_mixed_list_addition_only_defers_its_own_structured_operand() {
        let mut g = Graph::default();
        let item = g.port();
        let xs = g.list(item, true);
        let scalar = g.literal(Bound::scalar(Base::Int));
        let mixed = g.port();
        let append = g.port();
        g.request(mixed, mixed, Arithmetic::Add);
        g.request(append, append, Arithmetic::Add);
        g.flow(xs, mixed);
        g.flow(xs, append);
        g.flow(scalar, mixed);
        g.split_operator_bounds().unwrap();
        assert_eq!(g.product_bounds[&mixed], [xs]);
        assert!(!g.product_bounds.contains_key(&append));
        assert_eq!(g.pending, [(xs, append), (scalar, mixed)]);
    }

    #[test]
    fn written_scalar_results_enable_source_occurrences_without_inferred_caps() {
        let mut g = Graph::default();
        let inferred = g.port();
        g.require(inferred, Bound::scalar(Base::Int));
        assert_eq!(g.written_scalar_result(inferred), None);
        assert!(!g.source_closures_enabled());
        let cap = g.port();
        g.annotate(cap, Bound::NEVER);
        assert_eq!(g.written_scalar_result(cap), Some(Bound::NEVER));
        assert!(g.source_closures_enabled());
    }

    #[test]
    fn scalar_edges_preserve_first_occurrence_and_bound_conflicts() {
        let mut graph = Graph::default();
        let a = graph.literal(Bound::scalar(Base::Int));
        let b = graph.literal(Bound::scalar(Base::Bool));
        let t = graph.port();
        for src in [b, a, b, a] {
            graph.flow(src, t);
        }
        // A destination cap can expose a contradiction even before
        // the first operator is selected. Keep that probe and its error.
        assert!(graph.trivial_infix_probe());
        assert_eq!(graph.probe().solve(), Some(true));
        let mut conflict = graph.clone();
        conflict.require(t, Bound::scalar(Base::Int));
        assert!(!conflict.trivial_infix_probe());
        assert_eq!(conflict.probe().solve(), Some(false));
        assert_eq!(conflict.solve(), Some(false));
        assert_eq!(graph.prepare_shapes(None), Some(true));
        assert_eq!(&graph.before[t], [b, a]);
        assert!(graph.pending.is_empty());
    }

    #[test]
    fn isolated_stages_preserve_scalar_flow_and_bound_failures() {
        let mut g = Graph::default();
        let x = g.literal(Bound::scalar(Base::Int));
        let y = g.literal(Bound::scalar(Base::Bool));
        let result = g.port();
        let (a, b) = (g.row(), g.row());
        let stage = g.arrow(y, result, b);
        g.arrow(x, stage, a);
        for source in [y, x, y] {
            g.flow(source, result);
        }
        g.require(result, Bound::scalar(Base::Int));
        assert!(g.only_scalar_edges());
        // Resuming a prefix runs the full shape closure on the same graph.
        let mut full = g.clone();
        let mut prefix = full.default_prefix().unwrap();
        assert_eq!(full.solve_inner(Some(&mut prefix)), Some(false));
        assert_eq!(g.solve(), Some(false));
        assert_eq!(&g.before[result], [y, x]);
        assert_eq!(g.before[result], full.before[result]);
    }

    #[test]
    fn connected_cyclic_and_bounded_arrows_keep_shape_checks() {
        let mut g = Graph::default();
        let (x, y, row) = (g.port(), g.port(), g.row());
        let f = g.arrow(x, y, row);
        assert!(g.only_scalar_edges());

        let mut connected = g.clone();
        let (a, b, latent) = (connected.port(), connected.port(), connected.row());
        let target = connected.arrow(a, b, latent);
        connected.flow(f, target);
        assert!(!connected.only_scalar_edges());
        assert_eq!(connected.prepare_shapes(None), Some(true));
        assert_eq!(&connected.before[x], [a]);
        assert_eq!(&connected.before[b], [y]);

        let mut cyclic = g.clone();
        cyclic.parameter_arrow(x, Some(f), Some(y));
        assert!(!cyclic.only_scalar_edges());
        assert_eq!(cyclic.prepare_shapes(None), None);

        let mut capped = g.clone();
        capped.require(f, Bound::scalar(Base::Int));
        assert!(!capped.only_scalar_edges());
        assert_eq!(capped.prepare_shapes(None), None);

        g.callable(f);
        g.supply(f, Bound::scalar(Base::Int));
        assert!(!g.only_scalar_edges());
        assert_eq!(g.prepare_shapes(None), Some(false));
        assert!(matches!(g.product_error, Some(ProductError::Shape(..))));
    }

    #[test]
    fn materialized_fields_follow_the_skeleton_but_have_independent_ports() {
        // Insert in reverse order. The wide case has internal B-tree
        // nodes and multiple fields share the same child in the skeleton.
        for n in [0, 1, 2, 11, 12, 73] {
            let mut g = Graph::default();
            let a = g.port();
            let b = g.port();
            let source = g.port();
            let target = g.port();
            let mut shape = Product::new();
            for i in (0..n).rev() {
                shape.insert(Field::Name(format!("f{i}")), if i % 2 == 0 { a } else { b });
            }
            let original = shape.clone();
            let mut expanded = Expansion::default();
            let offset = g.ports.len();
            let mut width = width::Width::new(&mut g);
            width
                .align(&mut g, source, target, &shape, &mut expanded)
                .unwrap();
            assert_eq!(shape, original);
            assert!(
                expanded
                    .ports
                    .iter()
                    .eq(original.values().chain(original.values()))
            );
            assert_eq!(g.ports.len(), offset + 2 * n);
            assert_eq!(g.pending.len(), n);
            for (i, key) in original.keys().enumerate() {
                let x = g.products[&source][key];
                let y = g.products[&target][key];
                assert_eq!((x, y), (offset + i, offset + n + i));
                assert_eq!(g.pending[i], (x, y));
            }
        }
    }
}

pub(in super::super) fn merge_float_cells(
    plans: &mut rustc_hash::FxHashMap<Node, bool>,
    incoming: impl IntoIterator<Item = (Node, bool)>,
) {
    for (site, float) in incoming {
        plans
            .entry(site)
            .and_modify(|old| *old &= float)
            .or_insert(float);
    }
}

impl Graph {
    // Only the decision tables are transportable. A register check, a
    // specialized result or a CPS selection must run in the new driver.
    pub(super) fn can_record(&self, d: &Driver<'_>) -> bool {
        self.sequence_cells.is_empty()
            && self.casts.is_none()
            && self.result_calls.is_none()
            && self.local_result_plans.is_none()
            && (d.cps.is_none()
                || self
                    .methods
                    .iter()
                    .all(|(_, m)| matches!(m, MethodPlan::Effect(_))))
    }
}
