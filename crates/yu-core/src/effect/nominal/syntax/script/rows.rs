//! §4.7, §5.5c, §10.24. Infer open functions before specialization.
//! In an SCC all references use the same monomorphic ports. References
//! from later components open a fresh copy of the solved interface.
use super::arrays::Container;
use super::{
    bindings::{Definition, Param},
    *,
};
use crate::effect::call::Permission;
use crate::recursive::graph::{Schedule as CallOrder, partition};
use graph::{CallTarget, Graph, Id};

pub(super) mod arithmetic;
pub(super) use graph::representations::{Arguments as Received, Instance as Representations};
pub(super) use stored::Stamp;
#[cfg(not(target_family = "wasm"))]
mod bundled_scheme;
mod checkpoint;
pub(super) use checkpoint::{CheckedHeaders, HeaderPass, LayoutHeaders, ProgramPass, RunHeaders};
mod computation;
#[cfg(test)]
mod context;
mod defaults;
pub(super) mod floats;
mod frontier;
mod head_demand;
pub(super) mod integers;
use defaults::{Choice, Layout, Template};
mod display;
use computation::{ChainBuilder, GraphPlan, Plan, Transfer};
mod graph;
mod lexical_ports;
use lexical_ports::LexicalPorts;
mod incremental;
mod requirements;
mod retry;
use requirements::Requirements;
pub(super) use retry::LinkedWaits;
#[cfg(not(target_family = "wasm"))]
mod imported;
mod library;
pub(super) use incremental::{Deferred, Evidence, Revision};
pub use incremental::{EditError, Incremental, InferenceStats};
pub(super) use library::LibraryCache;
pub(in super::super) use library::LibrarySchemes;
mod matched;
mod nominal;
mod opening;
mod opening_program;
mod output_inputs;
#[cfg(not(target_family = "wasm"))]
mod portable;
mod product;
#[cfg(test)]
mod sequence;
use product::Product;
pub(super) use product::{Field, TreeArgument, TreePort};
mod shape;
mod signed;
mod source;
mod stored;
pub use signed::Activation;
pub(super) use source::{Arm, Clause, Handler, Queue, annotation};
pub(super) use stored::Store;

pub(super) use graph::{ColumnPlan, PortableColumns};

// Which part of the solved list element needs tagged storage.
// Only Item permits arbitrary values. A finite join must retain its
// alternatives when the location is opened by a later statement.
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, PartialEq, Eq)]
pub(super) enum AnyPosition {
    Item,
    // A mapper may have a known choice of layouts and an open
    // payload type. Only a closed choice can reopen a type center.
    Alternatives(Option<Rc<[ItemCenter]>>),
    OptionPayload {
        owner: usize,
        payload: Rc<Self>,
    },
    ProductFields {
        paths: Rc<[AnyPath]>,
        layout: ProductLayout,
    },
    ListElement {
        kind: Container,
        element: Rc<Self>,
    },
}

// A known arrangement of slots may still contain uninstantiated
// mapper inputs. Only a solved layout can be used as type evidence.
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, PartialEq, Eq)]
pub(super) enum ProductLayout {
    Solved(Rc<ItemCenter>),
    Open(Rc<ItemCenter<lists::RowShape>>),
    Unknown,
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, PartialEq, Eq)]
pub(super) struct AnyPath {
    // A missing key may stop a projection only at an optional field.
    pub keys: Vec<(Field, bool)>,
    // Reopen the selected field at its own list or option boundary.
    pub position: AnyPosition,
}

impl AnyPosition {
    // A computed product already has fixed sibling slots. A write
    // can add a tagged alternative without widening those slots.
    pub(super) fn keeps_product_slots(&self, plan: &Self) -> bool {
        matches!(
            self,
            Self::ProductFields {
                layout: ProductLayout::Solved(_),
                ..
            }
        ) && matches!(plan, Self::ProductFields { paths, .. }
                if paths.iter().any(|p| matches!(p.position, Self::Alternatives(_))))
    }

    pub(super) fn whole_item(&self) -> bool {
        matches!(self, Self::Item | Self::Alternatives(_))
    }

    pub(super) fn closed(&self) -> bool {
        match self {
            Self::Item => true,
            Self::Alternatives(parts) => parts.is_some(),
            Self::OptionPayload { payload, .. } => payload.closed(),
            Self::ProductFields { layout, .. } => matches!(layout, ProductLayout::Solved(_)),
            Self::ListElement { element, .. } => element.closed(),
        }
    }
}

// The closed part of a structural list's element type can cross
// declaration graphs. Never retain a graph port or reopen a weak
// variable as a fresh type at every write.
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, PartialEq, Eq)]
pub(super) enum ItemCenter<L = Bound> {
    Any,
    Union(Rc<[Self]>),
    Opt(usize, Rc<Self>),
    Fixed(L),
    List(Container, Rc<Self>),
    Product(Product<Self>, std::collections::BTreeSet<Field>),
}

// Layouts and solved bounds share a tree, but a layout can never
// supply a type to bind_item. This holds at nested list boundaries too.
pub(super) trait ItemLeaf: Sized {
    fn shape(&self) -> Option<lists::RowShape>;
    fn opaque(parts: Option<&Rc<[ItemCenter<Self>]>>) -> AnyPosition;
    fn product(center: Rc<ItemCenter<Self>>) -> ProductLayout;
}

// Site decisions of the source solver. They belong to this image's
// declaration roots and to the corresponding immutable schemes.
#[derive(Clone, Default)]
pub(super) struct Decisions {
    pub(super) construction_casts: rustc_hash::FxHashMap<Node, Rc<kinds::Term>>,
    pub(super) result_members: rustc_hash::FxHashMap<Node, Rc<result_members::Choices>>,
    pub(super) local_groups: rustc_hash::FxHashMap<Node, Rc<bindings::Group>>,
    pub(super) call_plans: rustc_hash::FxHashMap<Node, bool>,
    pub(super) field_checks: rustc_hash::FxHashSet<Node>,
    pub(super) reference_checks: rustc_hash::FxHashSet<Node>,
    pub(super) enum_lists: rustc_hash::FxHashMap<Node, usize>,
    pub(super) top_lists: rustc_hash::FxHashMap<Node, AnyPosition>,
    pub(super) top_cells: rustc_hash::FxHashMap<Node, Rc<ItemCenter>>,
    pub(super) binding_arrows: rustc_hash::FxHashSet<Node>,
    pub(super) float_cells: rustc_hash::FxHashMap<Node, bool>,
    pub(super) column_plans: rustc_hash::FxHashMap<Node, ColumnPlan>,
    pub(super) buffered_plans: rustc_hash::FxHashMap<Node, bool>,
    pub(super) method_plans: rustc_hash::FxHashMap<Node, usize>,
    pub(super) representations: rustc_hash::FxHashMap<Node, Base>,
    pub(super) fixed_roles: rustc_hash::FxHashMap<Node, Rc<HashMap<usize, Base>>>,
    pub(super) representation_calls: rustc_hash::FxHashMap<Node, Received>,
    pub(super) display_plans: rustc_hash::FxHashSet<Node>,
    pub(super) keyed_plans: rustc_hash::FxHashSet<Node>,
    // Methods whose receiver type is the expected type of the operand.
    pub(super) operand_plans: rustc_hash::FxHashSet<Node>,
    pub(super) callback_inputs: rustc_hash::FxHashMap<Node, Rc<Expected>>,
    // The type a receiver of several types enters at each method.
    pub(super) receiver_plans: rustc_hash::FxHashMap<Node, Arc<str>>,
    pub(super) reference_keys: std::cell::RefCell<HashMap<Node, u64>>,
    pub(super) numbers: rustc_hash::FxHashMap<Node, arithmetic::Plan>,
    lambdas: HashMap<Node, Arc<graph::representations::Bindings>>,
}

pub(super) const TREE_LIMIT: usize = 4096;

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug)]
pub(super) struct FreshCallback {
    pub name: String,
    pub start: u32,
    pub local_binding: Option<String>,
    pub captures: Vec<(String, Capture)>,
}

// An arm parameter has an assigned register before the first clause.
// Bindings introduced later need a slot per runtime leaf at Make.
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug)]
pub(super) enum Capture {
    Parameter,
    Unit,
    Value,
    Scalar,
    Tuple(Vec<Self>),
    Record(Vec<(String, Self)>),
    Optional(Box<Self>),
}

#[cfg(test)]
#[derive(Debug, PartialEq)]
struct GuardSyntax {
    pick: Key,
    ask: Key,
    clauses: String,
    ops: String,
}

// §6.3, §7.6. The two roles share their result type and projection
// machinery but select different dictionaries on the same receiver.
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Formatting {
    Display,
    Debug,
}

// A written premise may have no corresponding method site. Carry
// its origin through generalization so a closed call still checks it.
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug)]
struct FormatRequirement {
    receiver: Ty,
    role: Formatting,
    explicit: bool,
}

impl Formatting {
    pub(super) fn method(name: &str) -> Option<Self> {
        match name {
            "show" => Some(Self::Display),
            "debug" => Some(Self::Debug),
            _ => None,
        }
    }
    pub(super) fn named(name: &str, lib: &Prelude) -> Option<Self> {
        [Self::Display, Self::Debug]
            .into_iter()
            .find(|mode| mode.role() == name && mode.available(lib))
    }
    pub(super) fn available(self, lib: &Prelude) -> bool {
        self == Self::Display || lib.standard_entry
    }
    pub(super) fn role(self) -> &'static str {
        match self {
            Self::Display => "Display",
            Self::Debug => "Debug",
        }
    }
}

// A bundled scheme comes from this exact compiler build and declaration
// environment. Preserve all solved port IDs, constraints and source witnesses.
// A live store, capture or saved prefix belongs to its original driver and
// must reject the image. Test-only observations never enter the format.
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug)]
pub struct Scheme {
    // Derived from the completed type and arithmetic requirements only.
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    program: opening_program::Cache,
    result_requirements: Option<Arc<[source::ResultRequirement]>>,
    higher: Option<Arc<graph::constructors::Header>>,
    constructor_demands: Option<Arc<[Vec<(kinds::Term, Ty)>]>>,
    demands: Box<[(Id, graph::DemandSite)]>,
    pub(super) error_lifts: Box<[(usize, usize)]>,
    // A quantified variable of the written signature crosses an operation.
    pub(super) live_variables: bool,
    pure_rows: Vec<CheckedRow>,
    #[cfg(test)]
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    collector_report: Option<Box<str>>,
    #[cfg(test)]
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    guard_report: Option<Box<str>>,
    #[cfg(test)]
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    fold_report: Option<Box<str>>,
    #[cfg(test)]
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    index_report: Option<Box<str>>,
    #[cfg(test)]
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    loop_report: Option<Box<str>>,
    #[cfg(test)]
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    state_report: Option<Box<str>>,
    #[cfg(test)]
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    reply_report: Option<Box<str>>,
    #[cfg(test)]
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    exchange_report: Option<Box<str>>,
    #[cfg(test)]
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    local_report: Option<Box<str>>,
    #[cfg(test)]
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    family_report: Option<Box<str>>,
    #[cfg(test)]
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    multiplicity_report: Option<Box<str>>,
    #[cfg(test)]
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    guard_syntax: Option<Box<GuardSyntax>>,
    #[cfg(test)]
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    callback_state: Option<Box<CallbackState>>,
    #[cfg(test)]
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    transfers: Option<Box<str>>,
    #[cfg(test)]
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    context_report: Option<Box<context::Report>>,
    #[cfg(test)]
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    sequence: Option<Box<sequence::Source>>,
    #[cfg(test)]
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    shared_report: Option<Box<str>>,
    #[cfg(test)]
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    branches_report: Option<Box<str>>,
    #[cfg(test)]
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    dictionary_report: Option<Box<str>>,
    #[cfg(test)]
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    arithmetic_report: Option<Box<str>>,
    pub(super) callback_sources: Box<[CallbackRoute]>,
    pub(super) fresh_callbacks: Box<[FreshCallback]>,
    pub(super) scalar_bindings: Box<[rowan::TextRange]>,
    #[cfg_attr(not(target_family = "wasm"), serde(with = "bundled_scheme::absent"))]
    stored: Option<usize>,
    #[cfg_attr(not(target_family = "wasm"), serde(with = "bundled_scheme::absent"))]
    captures: Option<Box<graph::shared::Captures>>,
    weak_names: Box<[Id]>,
    ty: Ty,
    value_record_presence: Option<Arc<defaults::RecordResultView>>,
    elements: Requirements,
    displays: Vec<FormatRequirement>,
    arithmetic: Vec<Requirement>,
    // ComparisonInputs.staged. Both operands have one primitive domain.
    // Preserve all suppliers until either side selects it.
    orders: Vec<Order>,
    dispatch: Option<Box<graph::representations::Bindings>>,
    forwarding: Option<Box<graph::representations::Links>>,
    // A value prefix can retain a strict subset of the original slots.
    #[cfg_attr(not(target_family = "wasm"), serde(with = "bundled_scheme::absent"))]
    saved: Option<Arc<stored::Paths>>,
    has_origins: bool,
    template: Option<Box<Template>>,
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Debug)]
struct Order {
    inputs: [Box<[Id]>; 2],
    right_lower: Bound,
    methods: Option<Arc<[String]>>,
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug)]
pub(super) struct CallbackRoute {
    pub name: String,
    pub direct: Vec<String>,
    pub sources: Vec<String>,
}

#[cfg(test)]
#[derive(Debug, PartialEq, Eq)]
struct CallbackState {
    callback_first: bool,
    callback: Permission,
    action: Permission,
    graph: String,
    source: Option<String>,
    payload_source: Option<String>,
}

// §6.3. Fold has one input, keyed roles have a second independent input.
// The associated item is a value variable in the same scheme.
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug)]
struct Element {
    inputs: Vec<Id>,
    // RoleReceiver. Keep the concrete alternatives of a scalar owner
    // separate from variable IDs, which alone can witness sharing.
    lower: Bound,
    // A constructor can already be known while its key is still
    // polymorphic. Reopen its arguments in the caller's instance.
    receiver: Option<Box<Ty>>,
    key: Option<IndexKey>,
    item: Id,
    upper: Option<ItemBound>,
}

// Constraints on the selected dictionary's value are not lookup keys.
// A nullary struct has no arguments to reopen, only its declaration.
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug, Clone)]
enum ItemBound {
    Scalar(Bound),
    Nominal(Box<Head>),
    // Structural demands on one associated output form an
    // intersection, even when each occurrence observes different fields.
    Views(smallvec::SmallVec<[Arc<Ty>; 1]>),
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug, Default)]
struct IndexKey {
    collection: bool,
    explicit: bool,
    consumed: Vec<(Arc<Ty>, bool)>,
    nominal: Option<Head>,
    member: Option<Arc<attached::MemberSite>>,
    declaration: Option<Arc<attached::Signature>>,
    rows: Vec<(usize, Id)>,
    vars: Vec<Id>,
    lower: Bound,
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct Selector {
    // The second input wraps the receiver projection in a list-bearing
    // constructor. It cannot be learned from a sample element.
    collection: bool,
    explicit: bool,
    // Actual arguments to check against the answer after selection.
    // They must never flow into the inferred result or the lookup key.
    consumed: Box<[(Id, bool)]>,
    member: Option<Arc<attached::MemberSite>>,
    port: Id,
    // Each method occurrence has a separate origin for handler subtraction.
    // Equal slots in the same demand read the same dictionary entry.
    rows: Vec<(usize, Id)>,
    // None denotes the built-in Index contract.
    declaration: Option<Arc<attached::Signature>>,
}

#[derive(Clone)]
enum SelectionError {
    Role(String, attached::Selection),
    Unary(
        Arc<attached::Signature>,
        attached::ReceiverKey,
        Option<Arc<attached::MemberSite>>,
        attached::Selection,
    ),
}

impl SelectionError {
    fn diagnostic(self, site: &Node) -> Diagnostic {
        match self {
            Self::Unary(role, receiver, Some(member), issue) => {
                role.unary_error(&receiver, &member, issue, site)
            }
            // A role precondition has a receiver but no member call.
            Self::Unary(role, _, None, issue) => {
                Self::Role(role.name.clone(), issue).diagnostic(site)
            }
            Self::Role(name, issue) => error(
                site,
                match issue {
                    attached::Selection::Missing => Cause::Unknown(name),
                    attached::Selection::Conflict | attached::Selection::Open => {
                        Cause::InconsistentTypes
                    }
                    attached::Selection::Ambiguous => Cause::Ambiguous(name),
                },
            ),
        }
    }
}

impl Selector {
    fn role_id(&self) -> u64 {
        self.declaration.as_ref().map_or(attached::INDEX, |r| r.id)
    }

    fn unary(&self) -> Option<&attached::Signature> {
        self.declaration.as_deref().filter(|r| r.unary.is_some())
    }
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug)]
struct Requirement {
    // Scalar bounds are sets. A reopened matrix multiplication still
    // needs the original left and right parameter, including repeats.
    operands: Option<(Id, Id)>,
    sites: Vec<arithmetic::Site>,
    carrier: Id,
    op: Arithmetic,
    inputs: Vec<Id>,
    lower: Bound,
    structures: Vec<Ty>,
    // Only Div introduces an independent associated result.
    output: Option<(Id, Option<Bound>)>,
}

impl Requirement {
    // A derived carrier has no quantifier of its own. Its id keeps
    // the result edge across instantiation, even through a wrapper.
    fn derived(&self) -> bool {
        self.output.is_none() && self.inputs.binary_search(&self.carrier).is_err()
    }
}

// §4b.1. A declaration fixes an invariant center even when a
// literal also contributes. This order is independent of the choice
// of representative and of the list/array lower bound.
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
enum ItemOrigin {
    #[default]
    Unknown,
    Construction,
    Declaration,
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug)]
enum ListHead {
    Known(Container, ItemOrigin),
    Indexed { site: Id, sources: Box<[Id]> },
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug)]
enum Ty {
    // A positive top is a producer. In negative position an unrestricted
    // input remains Input(_, None), with no dependency in the result.
    Top,
    Input(Id, Option<Bound>),
    Output(Vec<Id>, Bound),
    Union(Vec<Ty>),
    List(Id, Box<Ty>, Option<Bound>, ListHead),
    Enum(Head, Box<Ty>),
    Packed(graph::Packed),
    Arrow(Arc<Ty>, Arc<ArrowRows>, Arc<Ty>),
    Product(Product<Ty>, Box<Layout>),
}

/// The conversions an inferred input can require (§6.5). Everything
/// polymorphic or invariant is absent.
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, PartialEq, Eq)]
pub(super) enum Expected {
    Name(Arc<str>),
    Product(std::collections::BTreeMap<String, Expected>),
    Arrow(Box<Expected>, Box<Expected>),
    Any,
}

impl Expected {
    fn read(ty: &Ty, input: bool) -> Self {
        match ty {
            Ty::Input(_, Some(b)) if input => Self::scalar(*b),
            Ty::Output(vars, b) if !input && vars.is_empty() => Self::scalar(*b),
            Ty::Enum(head, _) if head.layout.as_ref().is_some_and(|l| l.arity == 0) => {
                Self::Name(head.name.clone())
            }
            Ty::Product(fields, _) => Self::Product(
                fields
                    .iter()
                    .map(|(k, v)| {
                        let key = match k {
                            Field::Index(i) => i.to_string(),
                            Field::Name(name) => name.clone(),
                        };
                        (key, Self::read(v, input))
                    })
                    .collect(),
            ),
            Ty::Arrow(a, _, b) => Self::Arrow(
                Box::new(Self::read(a, !input)),
                Box::new(Self::read(b, input)),
            ),
            _ => Self::Any,
        }
    }

    fn scalar(b: Bound) -> Self {
        match b.scalars.sole_atom() {
            Some(atom) if b == Bound::scalar(atom) => Self::Name(atom.name().into()),
            _ => Self::Any,
        }
    }
}

impl Scheme {
    pub(super) fn expected_input(&self, index: usize) -> Option<Expected> {
        let mut ty = &self.ty;
        for _ in 0..index {
            let Ty::Arrow(_, _, result) = ty else {
                return None;
            };
            ty = result;
        }
        let Ty::Arrow(input, ..) = ty else {
            return None;
        };
        Some(Expected::read(input, true))
    }
}

// A name is obtained from the standard registry. The alias avoids
// treating the spelling as a borrow from the serialized input.
type OpaqueName = &'static str;

// §4. A bare payload parameter and a projected Fold item are both
// covariant. Keep the two declaration spaces disjoint.
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Nominal {
    Enum(usize),
    MultiEnum(usize),
    Error {
        parent: u64,
        unary: bool,
    },
    Struct {
        id: usize,
        unary: bool,
    },
    Projected(usize),
    Opaque(
        #[cfg_attr(
            not(target_family = "wasm"),
            serde(deserialize_with = "bundled_scheme::opaque")
        )]
        OpaqueName,
    ),
    Reference,
    // §4.5 closed structural variants, distinct from a nominal enum.
    Symbols,
}

impl Nominal {
    fn projected(name: &str, id: usize) -> Self {
        Self::opaque_name(name).map_or(Self::Projected(id), Self::Opaque)
    }

    fn opaque_name(name: &str) -> Option<OpaqueName> {
        if name == text::REF_LINES {
            Some(text::REF_LINES)
        } else {
            text::opaque(name)
        }
    }
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug, Clone)]
struct Head {
    owner: Nominal,
    name: Arc<str>,
    layout: Option<Arc<attached::Layout>>,
}

impl Head {
    // List parameters constrain each supplied payload, including when
    // the enclosing reader is generalized and opened again.
    fn list_input_payload(&self) -> bool {
        matches!(self.owner, Nominal::Enum(_) | Nominal::MultiEnum(_))
            || self.layout.as_ref().is_some_and(|layout| layout.arity != 0)
    }
}

// Independent causes of repetition. Resuming twice can repeat a
// suffix, but another arm visit requires another captured request.
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug)]
struct Replay {
    multi: Vec<Key>,
    enter: Vec<Key>,
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug)]
struct ArrowRows {
    // Preserve a block quote returned by a generalized document function.
    block_document: bool,
    // The written result view is independent of forwarding from its
    // producers. This is evidence for checking defaults, not a row.
    output_record_presence: Option<Arc<defaults::RecordResultView>>,
    // Order evidence for a closed computation used in a handler.
    last: Option<Last>,
    // Repeating a continuation duplicates only the suffix after a
    // matching, visible trigger. Preserve that test until application.
    replay: Option<Arc<Replay>>,
    // An explicit computation is available at this stage. It may be
    // consumed at a later one, or never occur in the result.
    arguments: Box<[(Id, Grant)]>,
    // The input may share a value variable with another parameter but
    // the computation contract must be installed on its own occurrence.
    named_input: bool,
    result: Vec<Atom>,
    families: Box<[Exchange<Ty>]>,
    // Flat, by original row id. A callback can itself send another
    // callback and a recursive component can send the original one.
    packets: Box<[LatentPacket]>,
    // Indices into result. A different operation on this row does
    // not supply a second instance of the one being intercepted.
    repeated: Box<[usize]>,
    suffixes: Box<[(Id, Resume)]>,
}

// An arm can resume the whole suffix. After projection, the evidence
// concerns one particular result key. It can require a joint bound
// across several possible triggering operations.
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Resume {
    Arm(Key),
    Projected(Key, Option<Arc<[Key]>>),
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug)]
pub(super) struct Family {
    pub name: String,
    pub arity: usize,
}

// §5.1a. None identifies a request on this result row. Some(r)
// identifies an arm that can see operations from input row r.
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Debug)]
struct Exchange<T> {
    family: Arc<Family>,
    key: Key,
    action: Option<Id>,
    // The open row may still mention a shallow suffix even after
    // specialization proved this particular request was consumed.
    consumed: bool,
    payload: Option<(usize, T)>,
    reply: Option<(usize, T)>,
    // Only rows bound by the parent act cross a send/handler boundary.
    callbacks: Box<[(usize, Id)]>,
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug)]
struct LatentPacket {
    id: Id,
    atoms: Vec<Atom>,
    sites: Box<[Exchange<Ty>]>,
    repeated: Box<[usize]>,
    suffixes: Box<[(Id, Resume)]>,
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Atom {
    Import(Id, Grant, Vec<Id>),
    Return(Id, Transport, Vec<Key>, Option<Box<Plan>>),
    Op(Operation, Option<Box<Plan>>),
}

type Key = (u64, u64);

// A fixed callback annotation constrains the operations supplied by
// the caller. It does not handle any of them in the constructor.
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug)]
struct CheckedRow {
    actual: Vec<Atom>,
    stored: Option<Arc<[Key]>>,
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Last {
    Junction,
    Operation(Key),
}

// The terminal endpoint and every input have their own annotation site.
// The row following each arrow limits just that application.
pub(super) struct StoredArrow {
    pub stages: Vec<StoredStage>,
    pub output: (Node, Payload),
}

pub(super) struct StoredStage {
    pub ty: Node,
    pub input: (Node, Payload),
    pub limit: Option<(Node, Permission)>,
}

pub(super) struct Callback {
    pub input: Option<Payload>,
    pub output: Option<Payload>,
    pub grant: Grant,
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Grant {
    pub permission: Permission,
    pub names: Vec<String>,
    // A lifted lexical capture reconnects an existing input. It does
    // not introduce a new function argument at the point of capture.
    pub captured: bool,
    // All declared operations, including those absent from the arms.
    // A computation can advertise a residual only after removing all.
    pub keys: Box<[Key]>,
}

impl Default for Grant {
    fn default() -> Self {
        Self {
            permission: Permission::Hidden,
            names: vec![],
            captured: false,
            keys: Box::default(),
        }
    }
}

/// Distinguish a callback forwarded as a value from one that runs.
/// This internal distinction is independent of the public row spelling.
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Transport {
    Call,
    Forward,
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct Operation {
    pub parent: u64,
    pub op: u64,
    // Propagation keeps the first label at each (row, parent, op).
    // Rows share its spelling even when an operation fans out.
    pub name: Arc<str>,
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct Bound {
    scalars: Union,
    unit: bool,
    range: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Payload {
    Top,
    Scalar(Bound),
    List(Bound),
    Packet(usize),
    Reply(usize),
    Record(usize),
    Enum(usize),
    IoResult(Bound),
    IoPair(Bound),
    NetResult(Option<usize>),
    SystemResult(crate::recursive::branch::handlers::SystemOp, Option<usize>),
    Local(usize),
    Parameter(usize),
}

impl Default for Bound {
    fn default() -> Self {
        Self::NEVER
    }
}

impl Bound {
    const NEVER: Self = Self {
        scalars: Union::NEVER,
        unit: false,
        range: false,
    };
    pub const UNIT: Self = Self {
        unit: true,
        ..Self::NEVER
    };
    pub(super) const RANGE: Self = Self {
        range: true,
        ..Self::NEVER
    };
    pub fn scalar(b: Base) -> Self {
        Self {
            scalars: Union::atom(b),
            ..Self::NEVER
        }
    }
    fn join(self, b: Self) -> Self {
        Self {
            scalars: self.scalars.lub(b.scalars),
            unit: self.unit || b.unit,
            range: self.range || b.range,
        }
    }
}

#[derive(Clone)]
pub(super) struct ReturnedSignature {
    pub inputs: usize,
    parameters: Rc<[Option<Id>]>,
    result: ReturnedResult,
}

#[derive(Clone)]
enum ReturnedResult {
    Inferred(Arc<Ty>),
    Unary(Rc<ColumnPlan>),
    Unprojected,
}

impl ReturnedSignature {
    pub(super) fn stored_function(d: &Driver<'_>, mut value: &Data) -> Option<Self> {
        while let Data::Restricted(_, f) = value {
            value = f;
        }
        if let Some((f, start)) = value.definition()
            && let Some(sig) = f.inferred.get().and_then(|s| s.returned_signature(start))
        {
            return Some(sig);
        }
        // A unary lambda's plan describes its result. For a longer
        // prefix the plan belongs to an accumulator, not to the reply.
        let inputs = bindings::values::returned_width(value);
        let result = match value {
            Data::Lambda(_, node, 0) if inputs == 1 && lambda::parameters(node).count() == 1 => {
                let plan = d.decisions.column_plans.get(node)?;
                ReturnedResult::Unary(Rc::new(plan.clone()))
            }
            _ if inputs > 1 => ReturnedResult::Unprojected,
            _ => return None,
        };
        Some(Self {
            inputs,
            parameters: Rc::new([]),
            result,
        })
    }
}

pub(super) enum PureResult {
    Scalar,
    Tuple,
    ClosedNominal,
}

impl Scheme {
    // A polymorphic result can share the storage of a caller-provided
    // value. Only a real input to the result, never a sibling of the
    // same shape, can supply this witness.
    pub(super) fn forwarded_input(&self, f: &Definition) -> Option<String> {
        if f.receiver.is_none()
            && let Ty::Output(ids, _) = self.after_inputs(f.params.len())?
            && ids.len() == 1
        {
            self.result_input(f)
        } else {
            None
        }
    }

    pub(super) fn result_input(&self, f: &Definition) -> Option<String> {
        let mut result = &self.ty;
        for _ in 0..f.params.len() {
            let Ty::Arrow(_, _, out) = result else {
                return None;
            };
            result = out;
        }
        let Ty::Output(keys, base) = result else {
            return None;
        };
        if *base != Bound::NEVER {
            return None;
        }
        let mut param = &self.ty;
        for arg in &f.params {
            let Ty::Arrow(input, _, out) = param else {
                return None;
            };
            if let Ty::Input(key, _) = &**input
                && keys.contains(key)
                && let bindings::Param::Pattern { node, .. } = arg
                && let Ok(pattern) = bindings::BindingShape::read_parameter(node)
                && pattern.head.kind() == K::IdentifierPattern
            {
                return identifier(&pattern.head).ok();
            }
            param = out;
        }
        None
    }

    pub(super) fn enum_result(&self, arity: usize) -> Option<(TreeFamily, Option<usize>)> {
        let mut result = &self.ty;
        for _ in 0..arity {
            let Ty::Arrow(_, _, out) = result else {
                return None;
            };
            result = out;
        }
        let head = match result {
            Ty::Enum(head, _) => head,
            Ty::Packed(block) => block.head(),
            _ => return None,
        };
        let owner = match head.owner {
            Nominal::Enum(id) | Nominal::MultiEnum(id) => TreeFamily::Enum(id),
            Nominal::Struct { id, .. } if head.layout.as_ref().is_some_and(|l| l.recursive) => {
                TreeFamily::Struct(id)
            }
            _ => return None,
        };
        // Reuse an argument's table only if the result retains its
        // parameter ports (or has exactly the same closed bounds).
        fn retains(arg: &Ty, out: &Ty) -> bool {
            match (arg, out) {
                (Ty::Input(i, bound), Ty::Output(keys, base)) => {
                    keys.contains(i) || (keys.is_empty() && *bound == Some(*base))
                }
                (Ty::Product(a, _), Ty::Product(b, _)) => {
                    a.len() == b.len()
                        && a.iter()
                            .all(|(k, x)| b.get(k).is_some_and(|y| retains(x, y)))
                }
                (Ty::Enum(a, x), Ty::Enum(b, y)) => a.owner == b.owner && retains(x, y),
                _ => false,
            }
        }
        let mut param = &self.ty;
        for i in 0..arity {
            let Ty::Arrow(input, _, out) = param else {
                return None;
            };
            if retains(input, result) {
                return Some((owner, Some(i)));
            }
            param = out;
        }
        Some((owner, None))
    }

    fn pure_output(&self, arity: usize) -> Option<&Ty> {
        if !self.error_lifts.is_empty() || !self.weak_names.is_empty() {
            return None;
        }
        let mut current = &self.ty;
        for _ in 0..arity {
            let Ty::Arrow(_, row, result) = current else {
                return None;
            };
            if !row.result.is_empty() || !row.families.is_empty() {
                return None;
            }
            current = result;
        }
        Some(current)
    }

    pub(super) fn pure_call(&self, arity: usize) -> bool {
        self.pure_output(arity).is_some()
    }

    pub(super) fn pure_result(&self, arity: usize) -> Option<PureResult> {
        let current = self.pure_output(arity)?;
        fn scalar_union_member(ty: &Ty) -> bool {
            match ty {
                Ty::Input(..) | Ty::Output(..) => true,
                Ty::Union(parts) => parts.iter().all(scalar_union_member),
                _ => false,
            }
        }
        match current {
            Ty::Input(..) | Ty::Output(..) => Some(PureResult::Scalar),
            Ty::Union(parts) if parts.iter().all(|part| scalar_union_member(part)) => {
                Some(PureResult::Scalar)
            }
            Ty::Product(fields, _) if product::tuple(fields) => Some(PureResult::Tuple),
            Ty::Packed(t) if t.head().layout.as_ref()?.arity == 0 => {
                Some(PureResult::ClosedNominal)
            }
            _ => None,
        }
    }

    pub(super) fn returned_signature(&self, arity: usize) -> Option<ReturnedSignature> {
        let mut ty = self.after_inputs(arity)?;
        let mut parameters = Vec::new();
        while let Ty::Arrow(input, _, out) = ty {
            parameters.push(match input.as_ref() {
                Ty::Input(i, _) => Some(*i),
                _ => None,
            });
            if !matches!(out.as_ref(), Ty::Arrow(..)) {
                return Some(ReturnedSignature {
                    inputs: parameters.len(),
                    parameters: parameters.into(),
                    result: ReturnedResult::Inferred(out.clone()),
                });
            }
            ty = out;
        }
        None
    }

    fn after_inputs(&self, count: usize) -> Option<&Ty> {
        let mut current = &self.ty;
        for _ in 0..count {
            let Ty::Arrow(_, _, rest) = current else {
                return None;
            };
            current = rest;
        }
        Some(current)
    }

    // §3.3, §5.5. A concrete non-arrow result cannot accept a
    // shifted positional argument as a computation. An open output
    // alone can still become a returned handler.
    pub(super) fn non_callable_result(&self, arity: usize) -> bool {
        fn known(ty: &Ty) -> bool {
            match ty {
                Ty::Output(_, b) => *b != Bound::NEVER,
                Ty::Union(parts) => parts.iter().all(known),
                Ty::Product(..) | Ty::List(..) | Ty::Enum(..) | Ty::Packed(_) => true,
                Ty::Top | Ty::Input(..) | Ty::Arrow(..) => false,
            }
        }
        self.after_inputs(arity).is_some_and(known)
    }

    pub(super) fn optional_at(&self, index: usize) -> bool {
        matches!(self.after_inputs(index), Some(Ty::Arrow(input,_,_)) if matches!(&**input,Ty::Product(_,layout) if layout.auto))
    }

    // A recursive specialization has one dictionary per solved demand.
    // Its key stays concrete on every back edge, including when the
    // method is selected by a helper called from this function.
    pub(super) fn has_arithmetic_inputs(&self) -> bool {
        self.arithmetic.iter().any(|d| !d.inputs.is_empty())
    }

    pub(super) fn dictionary_inputs(&self, f: &Definition) -> Vec<String> {
        let mut names = Vec::new();
        if self.elements.is_empty() && !self.has_arithmetic_inputs() {
            return names;
        }
        let mut t = &self.ty;
        if f.receiver.is_some()
            && let Ty::Arrow(_, _, rest) = t
        {
            t = rest;
        }
        for param in &f.params {
            let Ty::Arrow(input, _, rest) = t else { break };
            if let Ty::Input(i, _) = &**input
                && (self.arithmetic.iter().any(|d| d.inputs.contains(i))
                    || self
                        .elements
                        .iter()
                        .any(|e| e.key.as_ref().is_some_and(|k| k.vars.contains(i))))
                && let Param::Pattern { node, .. } = param
                && let Some(head) = node
                    .first_child()
                    .filter(|h| h.kind() == K::IdentifierPattern)
                && let Ok(name) = identifier(&head)
            {
                names.push(name);
            }
            t = rest;
        }
        names
    }

    pub(super) fn computation_stages(&self) -> impl Iterator<Item = bool> + '_ {
        let mut current = &self.ty;
        std::iter::from_fn(move || {
            let Ty::Arrow(_, row, rest) = current else {
                return None;
            };
            current = rest;
            Some(!row.arguments.is_empty())
        })
    }

    fn instantiate(&self, g: &mut Graph) -> Id {
        self.instantiate_at(g, None)
    }

    fn instantiate_at(&self, g: &mut Graph, site: Option<&Node>) -> Id {
        self.instantiate_target(g, site, 0)
            .value()
            .expect("value opening")
    }

    fn instantiate_target(&self, g: &mut Graph, site: Option<&Node>, direct: usize) -> CallTarget {
        let value = self.open_target(g, false, site, direct);
        g.instantiated(value);
        if let CallTarget::Value(root) = value
            && self.captures.is_none()
            && let Ty::List(i, item, None, _) = &self.ty
            && matches!(item.as_ref(),Ty::Output(vars,Bound::NEVER) if vars == &[*i])
        {
            g.general_empty(root);
        }
        value
    }

    fn open(&self, g: &mut Graph, preserve_boundary: bool, site: Option<&Node>) -> Id {
        self.open_target(g, preserve_boundary, site, 0)
            .value()
            .expect("value opening")
    }

    fn open_target(
        &self,
        g: &mut Graph,
        preserve_boundary: bool,
        site: Option<&Node>,
        direct: usize,
    ) -> CallTarget {
        let mut instance = Instance {
            arithmetic: &self.arithmetic,
            stored: self.stored,
            preserve_boundary,
            ..Default::default()
        };
        if let Some(captures) = &self.captures {
            captures.open(g, &mut instance);
        }
        for check in &self.pure_rows {
            let row = g.row();
            instance.open_row(g, &check.actual, (row, row), &[], &[]);
            if let Some(keys) = &check.stored {
                g.check_stored_row(row, keys.clone(), true);
            } else {
                g.pure_rows.push(row);
            }
        }
        for order in &self.orders {
            let [left, right] = &order.inputs;
            let a = instance.join(g, left, Bound::NEVER);
            let b = instance.join(g, right, order.right_lower);
            g.reopen_order(a, b, site, order.methods.clone());
        }
        for demand in &self.arithmetic {
            let carrier = instance.value(g, demand.carrier);
            g.supply(carrier, demand.lower);
            for ty in &demand.structures {
                let part = instance.open(g, ty, true);
                g.structure_bound(carrier, part);
            }
            for &i in &demand.inputs {
                let value = instance.value(g, i);
                g.flow(value, carrier);
            }
            let result = if let Some((i, cap)) = demand.output {
                let slot = instance.value(g, i);
                if let Some(b) = cap {
                    g.require(slot, b);
                }
                slot
            } else {
                carrier
            };
            if let Some((a, b)) = demand.operands {
                let left = instance.value(g, a);
                let right = instance.value(g, b);
                g.dense_ops.push((left, right, carrier, demand.op));
            }
            g.request(carrier, result, demand.op);
        }
        let first_slot = g.elements.len();
        let exposure = self.projection_witness(site);
        let projection = match exposure {
            Some(stored::Exposure::Direct(receiver, member)) => Some((receiver, member)),
            _ => None,
        };
        if let Some((receiver, _)) = projection {
            let witness = instance.value(g, receiver);
            // StoredReplay.Projection.uses_iff. Only this opening shares
            // the *input* witness. Every actual demand stays in the graph.
            for d in self.elements.iter() {
                instance.values.insert(d.inputs[0], witness);
            }
        }
        for demand in self.elements.iter() {
            let container = match &demand.receiver {
                Some(owner) => instance.open(g, owner, true),
                None => instance.join(g, &demand.inputs, demand.lower),
            };
            let key = demand.key.as_ref().map(|k| Selector {
                collection: k.collection,
                explicit: k.explicit,
                consumed: k
                    .consumed
                    .iter()
                    .map(|(ty, invariant)| (instance.open(g, ty, true), *invariant))
                    .collect(),
                member: k.member.clone(),
                declaration: k.declaration.clone(),
                rows: k
                    .rows
                    .iter()
                    .map(|&(slot, row)| {
                        let id = instance.tail(g, row);
                        g.dictionary_row(id);
                        (slot, id)
                    })
                    .collect(),
                port: {
                    if let Some(head) = &k.nominal {
                        let args = g.port();
                        g.product(args, Product::new(), true);
                        g.variant(head.clone(), args, true)
                    } else {
                        instance.join(g, &k.vars, k.lower)
                    }
                },
            });
            let element = instance.value(g, demand.item);
            match &demand.upper {
                Some(ItemBound::Scalar(b)) => g.require(element, *b),
                Some(ItemBound::Views(views)) => {
                    for view in views {
                        let required = instance.open(g, view, false);
                        g.flow(element, required);
                    }
                }
                Some(ItemBound::Nominal(head)) => {
                    let args = g.port();
                    g.product(args, Product::new(), false);
                    let required = g.variant((**head).clone(), args, false);
                    g.flow(element, required);
                }
                None => (),
            }
            g.elements.push((container, key, element));
        }
        #[cfg(test)]
        stored::replay::opened(g, site, first_slot);
        for demand in &self.displays {
            let id = instance.open(g, &demand.receiver, true);
            g.request_format(id, demand.role, demand.explicit);
        }
        // DirectArrow.project_iff. The outer declaration has no other
        // consumer. Argument, result and effect variables stay fresh.
        let eligible = direct != 0
            && self.template.is_none()
            && self.captures.is_none()
            && self.stored.is_none()
            && self.saved.is_none()
            && self.result_requirements.is_none()
            && self.constructor_demands.is_none()
            && self.higher.is_none()
            && self.value_record_presence.is_none()
            && exposure.is_none();
        let mut offsets = None;
        let target = match (&self.template, &self.ty) {
            (Some(t), ty) => CallTarget::Value(t.instantiate(g, &mut instance, ty)),
            (None, Ty::Arrow(dom, row, cod)) => {
                let direct = if eligible && !row.block_document {
                    direct
                } else {
                    0
                };
                if direct != 0
                    && site.is_some()
                    && matches!(dom.as_ref(), Ty::Input(..))
                    && (direct > 1 || !matches!(cod.as_ref(), Ty::Arrow(..)))
                    && let Some(relation) = self.program.relation(self, direct)
                {
                    if instance.values.is_empty()
                        && self.forwarding.is_none()
                        && let Some(frame) = relation.frame(g)
                    {
                        offsets = Some(frame);
                        relation.link(g, frame)
                    } else {
                        relation.compose(g, &mut instance)
                    }
                } else if let Some(program) = self.program.get(dom, row, cod, &self.arithmetic) {
                    program.execute(g, &mut instance, row, direct)
                } else if direct != 0 {
                    instance.open_consumed(g, dom, row, cod, direct)
                } else {
                    CallTarget::Value(instance.open(g, &self.ty, true))
                }
            }
            (None, ty) => CallTarget::Value(instance.open(g, ty, true)),
        };
        #[cfg(test)]
        {
            graph::source_probe::partial::opened(g, site, target);
            graph::source_probe::orders::opened(g, site, target);
        }
        if let CallTarget::Value(root) = target {
            if let (Some(requests), Some(node)) = (&self.result_requirements, site) {
                for r in requests.iter() {
                    r.open(node, root, g, &mut instance);
                }
            }
            if let (Some(demands), Some(node)) = (&self.constructor_demands, site) {
                for demand in demands.iter() {
                    let arguments = demand
                        .iter()
                        .map(|(pattern, t)| (pattern.clone(), instance.open(g, t, true)))
                        .collect();
                    g.remember_arguments(node, Some(arguments));
                }
            }
            if let (Some(h), Some(node)) = (&self.higher, site) {
                g.remember_application(root, node, h);
            }
            #[cfg(test)]
            if projection.is_some() {
                stored::replay::audit(|out| {
                    g.record_projection(self, site.unwrap(), first_slot, root, out)
                });
            }
        }
        if let (Some(bindings), Some(at)) = (&self.dispatch, site) {
            g.bind_arguments(at, target, bindings, &instance.values, offsets);
        } else if let (Some(links), Some(at)) = (&self.forwarding, site) {
            g.rebind_arguments(at, target, links, &instance.values);
        }
        if (self.dispatch.is_some() || self.forwarding.is_some() || self.saved.is_some())
            && !self.elements.is_empty()
        {
            g.open_role_slots(
                target,
                first_slot,
                self.elements.len(),
                site,
                projection.map(|(_, m)| m),
            );
        }
        if let CallTarget::Value(root) = target {
            if matches!(exposure, Some(stored::Exposure::Deferred)) {
                g.defer_projection(first_slot..first_slot + self.elements.len(), root);
            }
            if let Some(view) = &self.value_record_presence {
                g.result_record_views.insert(root, view.clone());
            }
        }
        let value = |key: &Id| match offsets {
            Some(frame) => frame.lookup(*key),
            None => instance.values.get(key).copied(),
        };
        for (key, site) in &self.demands {
            if let Some(id) = value(key) {
                g.record_demand(id, site.clone());
            }
        }
        for id in &self.weak_names {
            if let Some(value) = value(id) {
                g.weak_names.insert(value);
            }
        }
        target
    }
}

#[derive(Default)]
struct Instance<'a> {
    arithmetic: &'a [Requirement],
    derived: output_inputs::Derived<'a>,
    stored: Option<usize>,
    values: opening::Values,
    lists: opening::Names<4>,
    indexed: opening::Names<2>,
    tails: opening::Names<2>,
    records: opening::Names<2>,
    preserve_boundary: bool,
}

impl Instance<'_> {
    fn open_row(
        &mut self,
        g: &mut Graph,
        atoms: &[Atom],
        (latent, emissions): (Id, Id),
        suffixes: &[(Id, Resume)],
        repeated: &[usize],
    ) {
        let mut chains = computation::OpenChains::default();
        for (index, atom) in atoms.iter().enumerate() {
            let many = repeated.binary_search(&index).is_ok();
            match atom {
                Atom::Op(op, plan) => {
                    let origin = if let Some(plan) = plan {
                        let start = g.row();
                        chains.connect(self, g, plan, start, emissions);
                        start
                    } else {
                        emissions
                    };
                    g.emit(op.clone(), origin);
                    if many {
                        g.repeated_emissions.insert((origin, (op.parent, op.op)));
                    }
                }
                Atom::Import(i, grant, _) => {
                    // Passing a callback to a partially applied function
                    // must keep the permission of its remaining domain.
                    if self.preserve_boundary || grant.permission != Permission::Hidden {
                        g.opened.insert(latent, grant.clone());
                    }
                    let r = self.tail(g, *i);
                    if !grant.captured {
                        g.callback_rows.insert(r);
                    }
                    // A weak binding can project the shared tail itself
                    // when the module is closed, across several uses.
                    if self.stored.is_some() {
                        g.opened.entry(r).or_insert_with(|| grant.clone());
                    }
                    g.forward(latent, r);
                }
                Atom::Return(i, view, removed, plan) => {
                    let r = self.tail(g, *i);
                    let callback = g.callback_rows.contains(&r);
                    let mut r = r;
                    for (source, cut) in suffixes {
                        if source == i {
                            r = g.suffix(r, cut.clone());
                        }
                    }
                    if many {
                        let repeated = g.row();
                        if *view == Transport::Forward {
                            g.forward(r, repeated);
                        } else {
                            g.include(r, repeated);
                        }
                        g.repeated.insert(repeated);
                        r = repeated;
                    }
                    if callback && (many || !suffixes.is_empty()) {
                        g.callback_rows.insert(r);
                    }
                    if let Some(plan) = plan {
                        chains.connect(self, g, plan, r, latent);
                    } else if !removed.is_empty() {
                        let cut = g.residual(r, removed.clone(), latent);
                        if callback {
                            g.callback_rows.insert(cut);
                        }
                    } else if *view == Transport::Forward {
                        g.forward(r, latent);
                    } else {
                        g.include(r, latent);
                    }
                }
            }
        }
    }

    // RoleReceiver.reopened. The literal belongs to this occurrence.
    // Mutating a shared input would change other uses of the argument.
    fn join(&mut self, g: &mut Graph, inputs: &[Id], lower: Bound) -> Id {
        if let &[id] = inputs
            && lower == Bound::NEVER
        {
            return self.value(g, id);
        }
        let joined = g.literal(lower);
        for &i in inputs {
            let value = self.value(g, i);
            g.flow(value, joined);
        }
        joined
    }

    // A positive record view can reopen just the original parameter.
    // The negative view restores each required field, but may omit the
    // incoming lower bounds of the write. Reconnect them to the very
    // same storage. Read-only fields keep their ordinary width edges.
    fn reference_writes(&mut self, g: &mut Graph, write: &Ty, read: &Ty) -> bool {
        match (write, read) {
            (Ty::Product(w, _), Ty::Product(r, layout)) => {
                let mut changed = false;
                for (key, ty) in w {
                    if let Some(view) = r.get(key) {
                        changed |= self.reference_writes(g, ty, view);
                    }
                }
                if changed && let Some(&record) = self.records.get(&layout.id) {
                    g.field_writes.insert(record);
                }
                changed
            }
            (Ty::List(id, row, ..), Ty::List(_, view, ..)) => {
                // A named record reopens its parameter above, so
                // reconnect writes to the named fields themselves.
                // Tuple and sequence rows also supply a complete row.
                let record =
                    matches!(row.as_ref(), Ty::Product(fields, _) if !product::tuple(fields));
                if !record
                    && matches!(row.as_ref(), Ty::Product(..) | Ty::List(..))
                    && let Some(&to) = self.lists.get(id)
                {
                    let src = self.open(g, row, true);
                    g.flow(src, to);
                }
                if record || matches!(row.as_ref(), Ty::List(..)) {
                    self.reference_writes(g, row, view);
                }
                // List flow already relates the two item centers.
                false
            }
            (Ty::Output(vars, lower), Ty::Input(i, _))
                if *lower != Bound::NEVER || vars.iter().any(|x| x != i) =>
            {
                let to = self.value(g, *i);
                g.field_writes.insert(to);
                g.note_branch_join(to);
                // The read of this same location already supplies itself.
                // Routing it back through a join would impose the shape
                // of a new source before a caller can supply any.
                for &source in vars {
                    let from = self.value(g, source);
                    g.flow(from, to);
                }
                if *lower != Bound::NEVER {
                    let from = g.literal(*lower);
                    g.flow(from, to);
                }
                true
            }
            (Ty::Union(parts), Ty::Input(i, _)) => {
                let to = self.value(g, *i);
                g.field_writes.insert(to);
                g.note_branch_join(to);
                for part in parts {
                    if matches!(part, Ty::Output(..)) {
                        self.reference_writes(g, part, read);
                    } else {
                        let src = self.open(g, part, true);
                        g.alternative(src, to);
                    }
                }
                true
            }
            _ => false,
        }
    }

    fn open(&mut self, g: &mut Graph, ty: &Ty, pos: bool) -> Id {
        match ty {
            Ty::Packed(t) => t.open(g, pos),
            Ty::Enum(head, item) => {
                let value = if head.layout.is_some()
                    && let Ty::Output(vars, Bound::NEVER) = item.as_ref()
                    && let [source] = vars.as_slice()
                    && let Some(&tuple) = self.values.get(source)
                {
                    tuple
                } else {
                    self.open(g, item, pos)
                };
                if !pos
                    && head.owner == Nominal::Reference
                    && let Ty::Arrow(write, _, read) = item.as_ref()
                    && matches!(read.as_ref(), Ty::List(..) | Ty::Product(..))
                {
                    self.reference_writes(g, write, read);
                }
                // A positive just contributes a payload lower bound,
                // just like its source constructor. A sibling just
                // may supply a product of a different width.
                let value =
                    if pos && g.option_head(head) && matches!(item.as_ref(), Ty::Product(..)) {
                        let payload = g.port();
                        g.alternative(value, payload);
                        payload
                    } else {
                        value
                    };
                g.variant(head.clone(), value, pos)
            }
            Ty::List(i, item, upper, kind) => {
                let center = if let Some(&id) = self.lists.get(i) {
                    // The same center may first occur in the domain and
                    // then in the result. Its negative view limits tags,
                    // but cannot supply untouched alternatives on return.
                    if matches!(&**item, Ty::List(..))
                        || !pos
                            && matches!(&**item, Ty::Product(fields, layout) if layout.input && !product::tuple(fields))
                        || pos
                            && matches!(&**item, Ty::Enum(head, _) if head.owner == Nominal::Symbols)
                    {
                        let view = self.open(g, item, pos);
                        if pos {
                            g.flow(view, id);
                        } else {
                            g.flow(id, view);
                        }
                    }
                    id
                } else {
                    // Keep the input view on nested collections, tuples and
                    // parameterized tags across a second generalization.
                    let structured_input = !pos
                        && (matches!(&**item, Ty::List(..))
                            || matches!(&**item, Ty::Enum(h, _) if h.list_input_payload())
                            || matches!(&**item, Ty::Product(fields, layout) if product::tuple(fields) || layout.input));
                    // SequenceScheme.append_iff. Even if the result is
                    // discarded, each new row must fit the caller's
                    // invariant center. Reopen the construction edges
                    // before the first occurrence populates the cache.
                    let id = if !pos
                        && matches!(kind, ListHead::Known(_, ItemOrigin::Construction))
                        && let Ty::Union(parts) = item.as_ref()
                        && parts
                            .iter()
                            .any(|p| matches!(p, Ty::Output(vars, _) if vars.contains(i)))
                        && parts
                            .iter()
                            .any(|p| matches!(p, Ty::Product(..) | Ty::Enum(..)))
                        // A whole supplier joined with the input may also
                        // supply a field. Keep those edges separate so
                        // alignment cannot equate that field to its parent.
                        && parts
                            .iter()
                            .all(|p| !matches!(p, Ty::Output(vars, _) if vars.len() > 1))
                    {
                        let id = g.literal_center();
                        for part in parts {
                            let from = self.open(g, part, true);
                            g.flow(from, id);
                        }
                        id
                    } else {
                        self.open(g, item, !structured_input)
                    };
                    // A write can contribute a product directly or through
                    // a second input. Settle the destination's any slots
                    // before aligning its fields with either alternative.
                    if matches!(item.as_ref(), Ty::Union(parts)
                        if parts.iter().any(|part| matches!(part, Ty::Product(..))))
                        || matches!(item.as_ref(), Ty::Output(vars, _) if vars.len() > 1)
                    {
                        g.note_branch_join(id);
                    }
                    // A projected list can expose its own invariant center
                    // again (e.g. list a -> opt a). Reconnect that variable
                    // in both directions, without reversing lower bounds
                    // from unrelated arguments of a list constructor.
                    if let Ty::Output(vars, _) = item.as_ref()
                        && vars.contains(i)
                    {
                        let center = self.value(g, *i);
                        g.flow(id, center);
                    }
                    if let Some(b) = upper {
                        g.require(id, *b);
                    }
                    // §4b.1, §6.5. A constructed item (even a single
                    // callback result) supplies a lower bound. Settle the
                    // caller's any demand before joining structural inputs.
                    let id = if pos
                        && matches!(kind, ListHead::Known(_, ItemOrigin::Construction))
                        && matches!(item.as_ref(), Ty::Product(..) | Ty::List(..))
                    {
                        let center = g.literal_center();
                        g.flow(id, center);
                        center
                    } else {
                        id
                    };
                    self.lists.insert(*i, id);
                    id
                };
                // A list center supplies values to every reader. At
                // a negative occurrence its fixed enum owner or closed
                // tag set also constrains the caller, even in dead code.
                let fixed = match item.as_ref() {
                    Ty::Packed(_) => true,
                    Ty::Enum(head, args) => {
                        head.owner == Nominal::Symbols
                            || (matches!(head.owner, Nominal::MultiEnum(_))
                                && matches!(args.as_ref(), Ty::Product(fields, _) if fields.is_empty()))
                    }
                    _ => false,
                };
                if !pos && fixed {
                    let required = self.open(g, item, false);
                    g.flow(center, required);
                }
                match kind {
                    ListHead::Known(kind, origin) => {
                        let fresh = pos
                            && !matches!(item.as_ref(), Ty::Output(vars, _) if vars.contains(i));
                        g.reopen_item(center, *origin, fresh);
                        g.sequence(center, pos, *kind)
                    }
                    ListHead::Indexed { site, sources } => {
                        let id = self.indexed.intern(*site, || g.port());
                        g.bind_indexed(id, center, pos);
                        for &source in sources {
                            let from = self.indexed.intern(source, || g.port());
                            g.flow(from, id);
                        }
                        id
                    }
                }
            }
            Ty::Union(parts) => {
                let result = g.port();
                // Opening the alternatives of a published scheme
                // must also restore their common join site.
                if pos && parts.len() > 1 {
                    g.note_branch_join(result);
                }
                for part in parts {
                    let lower = self.open(g, part, true);
                    if matches!(part, Ty::List(..) | Ty::Product(..)) {
                        // The caller may already demand a fixed shape.
                        // Only a still-open output can defer this bound.
                        g.alternative(lower, result);
                    } else {
                        g.flow(lower, result);
                    }
                }
                result
            }
            Ty::Product(fields, layout) => {
                let id = g.port();
                if pos && layout.retain_field_view {
                    g.sealed_record_views.insert(id);
                }
                if pos && layout.declaration.is_none() && !layout.sources.is_empty() {
                    if layout.retain_field_view {
                        if !layout.optional.is_empty() {
                            g.optional.insert(id, layout.optional.clone());
                        }
                        let view = fields
                            .iter()
                            .map(|(key, ty)| (key.clone(), self.open(g, ty, true)))
                            .collect();
                        g.product(id, view, false);
                    }
                    // Reopening a positive record reconstructs the join
                    // of its original producers. Resolve any-valued
                    // fields before aligning the other producers again.
                    if layout.sources.len() > 1 {
                        g.note_branch_join(id);
                    }
                    for src in &layout.sources {
                        let item = match src {
                            defaults::Origin::Parameter(i) => {
                                let source = self.records.intern(*i, || g.port());
                                g.record_result_source(source)
                            }
                            defaults::Origin::Literal(t) => self.open(g, t, true),
                        };
                        g.flow(item, id);
                    }
                    return id;
                }
                if let Some(spread) = &layout.spread {
                    let base = self.open(g, &spread.tail, true);
                    let fixed = spread
                        .fixed
                        .iter()
                        .map(|k| (k.clone(), self.open(g, &fields[k], true)))
                        .collect();
                    g.spread(id, base, fixed);
                    return id;
                }
                if !layout.optional.is_empty() {
                    g.optional.insert(id, layout.optional.clone());
                }
                let items = fields
                    .iter()
                    .map(|(k, v)| {
                        let field = self.open(g, v, pos);
                        if layout.declaration.is_some()
                            && let Ty::Output(vars, b) = v
                            && vars.is_empty()
                            && *b != Bound::NEVER
                        {
                            g.annotate(field, *b);
                        }
                        (k.clone(), field)
                    })
                    .collect();
                g.product(id, items, pos || layout.declaration.is_some());
                if let Some(declaration) = &layout.declaration {
                    g.invariant_record(id, declaration);
                    return id;
                }
                if pos {
                    return id;
                }
                let actual = if product::tuple(fields) {
                    id
                } else {
                    let actual = self.records.intern(layout.id, || g.port());
                    if let Some(reads) = &layout.reads {
                        g.field_reads.insert(id, reads.clone());
                        g.queue_record_read(actual, id);
                    } else {
                        g.flow(actual, id);
                    }
                    g.declared_input(actual, id);
                    if layout.auto {
                        g.automatic.insert(actual);
                    }
                    actual
                };
                // This is evidence from the opened scheme, before any
                // caller can strengthen its result or its argument port.
                let required: Box<[_]> = fields
                    .keys()
                    .filter(|key| matches!(key, Field::Name(_)) && !layout.optional.contains(key))
                    .cloned()
                    .collect();
                if !required.is_empty()
                    || g.products[&id]
                        .values()
                        .any(|child| g.opened_products.contains_key(child))
                {
                    g.opened_products
                        .entry(actual)
                        .or_default()
                        .push(defaults::OpenedProduct {
                            demand: id,
                            required,
                        });
                }
                actual
            }
            Ty::Top => {
                let id = g.port();
                g.annotate_top(id);
                id
            }
            Ty::Input(i, upper) => {
                let id = self.value(g, *i);
                if let Some(b) = upper {
                    g.require(id, *b);
                }
                id
            }
            Ty::Output(inputs, lower) => {
                let id = Self::start_output(g, *lower, inputs.len());
                self.for_output_input(inputs, |this, i| {
                    let from = this.value(g, i);
                    Self::connect_output(g, id, from, *lower, inputs.len());
                });
                id
            }
            Ty::Arrow(dom, row, cod) => {
                let stage = self.open_stage(g, dom, row, cod, pos);
                Self::materialize(g, stage, row.block_document, pos)
            }
        }
    }

    fn start_output(g: &mut Graph, lower: Bound, arity: usize) -> Id {
        let id = g.literal(lower);
        // Preserve the original arity even when some sources reach this
        // result through an arithmetic carrier.
        if arity > 1 && lower == Bound::NEVER {
            g.note_branch_join(id);
        }
        id
    }

    fn connect_output(g: &mut Graph, id: Id, from: Id, lower: Bound, arity: usize) {
        if lower == Bound::NEVER {
            g.flow(from, id);
            if arity == 1 {
                g.forwarded_output(id, from);
            }
        } else {
            g.alternative(from, id);
        }
    }

    fn materialize(g: &mut Graph, stage: graph::Arrow, block_document: bool, pos: bool) -> Id {
        let id = g.arrow(stage.input, stage.output, stage.latent);
        if block_document {
            g.mark_block_document(id);
        }
        if !pos {
            g.callable(id);
        }
        id
    }

    fn named_input(g: &mut Graph, input: Id) -> Id {
        let occurrence = g.port();
        g.bind_named_value(occurrence, input);
        g.declared_input(occurrence, input);
        occurrence
    }

    fn open_stage(
        &mut self,
        g: &mut Graph,
        dom: &Ty,
        row: &ArrowRows,
        cod: &Ty,
        pos: bool,
    ) -> graph::Arrow {
        let mut input = self.open(g, dom, !pos);
        if row.named_input {
            input = Self::named_input(g, input);
        }
        let output = self.open(g, cod, pos);
        self.finish_stage(g, input, row, output)
    }

    // SpineProjection.project_iff. The uncompiled interpreter and
    // shared program both retain the first escaping result. Only a
    // syntactically declared arrow can be another consumed stage.
    fn open_consumed(
        &mut self,
        g: &mut Graph,
        dom: &Ty,
        row: &ArrowRows,
        cod: &Ty,
        direct: usize,
    ) -> CallTarget {
        let mut input = self.open(g, dom, false);
        if row.named_input {
            input = Self::named_input(g, input);
        }
        let output = if direct > 1
            && row.output_record_presence.is_none()
            && let Ty::Arrow(next, rows, rest) = cod
            && !rows.block_document
        {
            self.open_consumed(g, next, rows, rest, direct - 1)
        } else {
            self.open(g, cod, true).into()
        };
        let stage = self.finish_stage(g, input, row, output);
        g.direct_stage(stage)
    }

    fn finish_stage<Out: Copy + Into<CallTarget>>(
        &mut self,
        g: &mut Graph,
        input: Id,
        row: &ArrowRows,
        output: Out,
    ) -> graph::Arrow<Out> {
        if let Some(view) = &row.output_record_presence {
            // The codomain is already an opened occurrence.
            // Do not replace any producer edges with the view.
            g.result_record_views
                .insert(output.into().expect_value(), view.clone());
        }
        let latent = g.row();
        if let Some(last) = row.last {
            g.last.insert(latent, last);
        }
        for (i, grant) in &row.arguments {
            let r = self.tail(g, *i);
            g.add_action(input, r);
            g.opened.insert(r, grant.clone());
        }
        let emissions = if let Some(plan) = &row.replay
            && let Some(source) = row.result.iter().find_map(|a| match a {
                Atom::Return(i, ..) => Some(*i),
                _ => None,
            }) {
            let action = self.tail(g, source);
            g.replay_after(action, latent, plan.clone())
        } else {
            latent
        };
        self.open_row(
            g,
            &row.result,
            (latent, emissions),
            &row.suffixes,
            &row.repeated,
        );
        for site in &row.families {
            self.open_exchange(g, site, latent);
        }
        for packet in &row.packets {
            let id = self.tail(g, packet.id);
            self.open_row(
                g,
                &packet.atoms,
                (id, id),
                &packet.suffixes,
                &packet.repeated,
            );
            for site in &packet.sites {
                self.open_exchange(g, site, id);
            }
        }
        graph::Arrow {
            input,
            output,
            latent,
        }
    }
}

// During §6.3 premise discovery, helper schemes can still refer to
// incomplete nominal layouts. They are local to that discovery pass.
// Only the final pass may insert into Definition::inferred.
pub(super) type Preview = Rc<HashMap<*const Definition, Arc<Scheme>>>;

impl Driver<'_> {
    pub(super) fn preview_helpers(&mut self, group: &[Rc<Definition>]) -> Check<Preview> {
        let mut schedule = Schedule {
            preview: Some(Preview::default()),
            ..Schedule::default()
        };
        self.solve_groups(group, &mut schedule)?;
        Ok(schedule.preview.unwrap())
    }

    pub(super) fn infer_rows(&mut self, group: &mut Vec<Rc<Definition>>) -> Check<()> {
        self.solve_groups(group, &mut Schedule::default())?;
        group.clear();
        Ok(())
    }

    fn solve_groups(&mut self, group: &[Rc<Definition>], schedule: &mut Schedule) -> Check<()> {
        self.solve_with(group, schedule, None, None)
    }

    pub(super) fn infer_linked_rows(
        &mut self,
        group: &[Rc<Definition>],
        linked_waits: Option<&mut LinkedWaits>,
    ) -> Check<()> {
        if !self.sleeping.is_empty() && !group.is_empty() {
            // An initializer can settle a receiver after header checking.
            return self.solve_requested(group.to_vec());
        }
        // Linked values and their projected schemes use the same
        // immutable slot keys. Restricted bindings also have evidence
        // indexed by a separate weak key, outside that table.
        let linked_waits = linked_waits.filter(|_| !self.stored.active());
        self.solve_with(group, &mut Schedule::default(), None, linked_waits)
    }

    // MethodDemand.selection_fixed. Keep the complete table for name
    // resolution, and register nominal bodies without solving them.
    pub(super) fn start_methods(&mut self, group: &[Rc<Definition>]) -> Check<()> {
        let mut roots = Vec::new();
        for f in group {
            if f.receiver.is_some() && !self.bundled.in_console(&f.body) {
                self.sleeping.insert(Rc::as_ptr(f), f.clone());
            } else {
                roots.push(f.clone());
            }
        }
        self.solve_requested(roots)
    }

    // MethodDemand.Rounds.bound. Each new round removes at least one
    // declaration from the index. Keep every reached member in the group:
    // an unseen edge can close a cycle through a previous caller.
    fn solve_requested(&mut self, mut group: Vec<Rc<Definition>>) -> Check<()> {
        // The lookup table is fixed throughout this expansion. Carry only
        // the selected waits, never the previous partition or its order.
        let mut waits = LinkedWaits::default();
        while !group.is_empty() {
            let mut schedule = Schedule {
                discover: Some(Vec::new()),
                ..Schedule::default()
            };
            let result = self.solve_with(&group, &mut schedule, None, Some(&mut waits));
            if !schedule.collect_methods(&mut self.sleeping, &mut group) {
                return result;
            }
        }
        // A computed capture may still be waiting for its initializer.
        // The ordinary publication and use sites enforce completeness.
        Ok(())
    }

    // An executable expression has no enclosing inference component.
    // Its resolved method is the sole additional root.
    pub(super) fn require_method(&mut self, f: &Rc<Definition>) -> Check<()> {
        if let Some(method) = self.sleeping.remove(&Rc::as_ptr(f)) {
            self.solve_requested(vec![method])?;
        }
        Ok(())
    }

    pub(super) fn infer_revision(
        &mut self,
        group: &[Rc<Definition>],
        rev: &mut Revision<'_>,
    ) -> Check<()> {
        self.solve_with(group, &mut Schedule::default(), Some(rev), None)
    }

    fn solve_with(
        &mut self,
        group: &[Rc<Definition>],
        schedule: &mut Schedule,
        mut revision: Option<&mut Revision<'_>>,
        linked_waits: Option<&mut LinkedWaits>,
    ) -> Check<()> {
        if group.is_empty() {
            return Ok(());
        }
        let ids: rustc_hash::FxHashMap<_, _> = group
            .iter()
            .enumerate()
            .map(|(i, f)| (Rc::as_ptr(f), i))
            .collect();
        let resolve = |i: usize| -> Candidates {
            self.declaration_reads(&group[i])
                .filter_map(|(_, value)| {
                    let target = value?.row_definition()?;
                    ids.get(&Rc::as_ptr(target)).copied()
                })
                .collect()
        };
        schedule.edges = match revision.as_deref_mut() {
            Some(rev) => rev.references(group.len(), resolve),
            None => Rc::new((0..group.len()).map(resolve).collect()),
        };
        schedule.ids = ids;
        let suspend = revision.is_none() && schedule.preview.is_none() && self.suspendable();
        let recorded = match self.selections {
            Some(editor::Members::Inspect { observed, .. }) => Some(observed),
            _ => None,
        };
        let mut suspended = retry::Suspensions::new(linked_waits);
        let mut buffers = graph::Buffers::default();
        // Only the first pass sees the lexical graph. A retry must
        // partition again after method selection has added dependencies.
        let mut initial = revision.as_deref().and_then(Revision::initial_order);
        loop {
            schedule.changed = false;
            let saved = initial.take();
            let order = CallOrder::new(&schedule.edges, saved.as_ref().map(|v| v.as_slice()));
            for component in order.iter() {
                let component = component.as_ref();
                if schedule.scheme(&group[component[0]]).is_some() {
                    continue;
                }
                let members: smallvec::SmallVec<[_; 2]> =
                    component.iter().map(|&i| group[i].as_ref()).collect();
                // The emitter must close a back edge even when it goes
                // through a peer and no body mentions its own name.
                if members.len() > 1 || schedule.edges[component[0]].contains(&component[0]) {
                    for f in &members {
                        if let Some(issue) = f.scalar_duplicate() {
                            return Err(self.locate(&f.body, issue));
                        }
                        if schedule.preview.is_none() {
                            f.recursive.set(true);
                        }
                    }
                }
                schedule.blocker = retry::Missing::None;
                schedule.requested = false;
                if suspend
                    && schedule.frozen.is_empty()
                    && suspended.waiting(component, group, schedule)
                {
                    continue;
                }
                let mut pending = None;
                if let Some(rev) = revision.as_deref_mut() {
                    if rev.restore(component, group, schedule, &mut pending) {
                        continue;
                    }
                    schedule.observed = Some(Vec::new());
                }
                #[cfg(not(target_family = "wasm"))]
                let tracking = if schedule.imported.is_none() {
                    None
                } else {
                    match schedule.imported_step(component, group, self) {
                        imported::Step::Restored => continue,
                        imported::Step::Solve(before) => before,
                    }
                };
                let before = revision.as_ref().map(|_| self.plan_count());
                self.missed_slot.set(false);
                if let Some(writes) = recorded {
                    writes.set(false);
                }
                #[cfg(not(target_family = "wasm"))]
                if schedule.delayed.is_some() && schedule.restore_delayed(component, group, self) {
                    continue;
                }
                let solved = if suspend
                    && schedule.frozen.is_empty()
                    && let [owner] = component
                    && let Some(target) = head_demand::missing(self, group, schedule, *owner)
                {
                    schedule.defer(*owner, Rc::as_ptr(&group[target]));
                    None
                } else {
                    source::component(self, &members, schedule, &mut buffers)
                };
                if let Some(schemes) = solved {
                    for (f, s) in members.iter().zip(schemes?) {
                        let scheme = match revision.as_deref_mut() {
                            Some(rev) => rev.intern(s),
                            None => Arc::new(s),
                        };
                        if let Some(preview) = &mut schedule.preview {
                            Rc::make_mut(preview).insert(std::ptr::from_ref(*f), scheme);
                        } else {
                            self.stored.note(&scheme);
                            let _ = f.inferred.set(scheme);
                        }
                    }
                } else if suspend
                    && schedule.frozen.is_empty()
                    && !recorded.is_some_and(|writes| writes.get())
                {
                    // An uninitialized slot cannot change during this
                    // solve, but it can change before the next cut.
                    suspended.record(component, group, schedule, self);
                }
                #[cfg(not(target_family = "wasm"))]
                if let Some(delayed) = schedule.delayed.as_mut() {
                    delayed.record(component, group, self);
                }
                if let Some(rev) = revision.as_deref_mut()
                    && before == Some(self.plan_count())
                    && !schedule.changed
                    && schedule.missing.is_none()
                    && schedule.invalid.is_none()
                {
                    rev.record(pending, component, group, schedule);
                }
                #[cfg(not(target_family = "wasm"))]
                if let Some(size) = tracking {
                    schedule.record_imported(component[0], size, self, group);
                }
                if let Some(e) = schedule.invalid.take() {
                    return Err(e);
                }
            }
            if !schedule.changed {
                break;
            }
        }
        if schedule.preview.is_none()
            && let Some(f) = group
                .iter()
                .find(|f| !f.clauses.is_empty() && schedule.scheme(f).is_none())
        {
            return Err(self.locate(&f.body, unsupported(&f.clauses[0])));
        }
        for f in group.iter() {
            if let Some(issue) = f.scalar_duplicate()
                && schedule.scheme(f).is_none()
            {
                return Err(self.locate(&f.body, issue));
            }
        }
        if let Some(missing) = schedule.missing.take() {
            return Err(missing);
        }
        Ok(())
    }
}

// Most declarations have zero, one or two local reads. Keep those targets
// inline, including when an edit has to renumber a whole graph.
type Candidates = smallvec::SmallVec<[usize; 2]>;

// Only an unresolved component can gain an edge. Reading an unsolved
// target always suspends the caller, so a published component cannot
// depend on any suspended definition. Each retry adds a new edge.
#[derive(Default)]
struct Schedule {
    #[cfg(not(target_family = "wasm"))]
    imported: Option<Box<imported::Batch>>,
    #[cfg(not(target_family = "wasm"))]
    delayed: Option<Box<checkpoint::Pass>>,
    preview: Option<Preview>,
    // A private query for the shape of a returned value. It cannot
    // publish a scheme, a method selection or an effect bound.
    shape_only: bool,
    // A solved component may have written evidence outside Decisions.
    transferring: bool,
    // Record only required, resolved reads outside the current group.
    discover: Option<Vec<*const Definition>>,
    members_only: bool,
    reentry: Option<source::Reentry>,
    invalid: Option<Diagnostic>,
    missing: Option<Diagnostic>,
    waiting: bool,
    blocker: retry::Missing,
    requested: bool,
    observed: Option<Vec<usize>>,
    // Internal pointers only. Declaration order comes from the group.
    ids: rustc_hash::FxHashMap<*const Definition, usize>,
    edges: Rc<Vec<Candidates>>,
    changed: bool,
    // Two linked files may have a method at the same byte offset.
    frozen: HashMap<(usize, u32), (usize, Handler)>,
}

impl Schedule {
    fn collect_methods(
        &mut self,
        pending: &mut rustc_hash::FxHashMap<*const Definition, Rc<Definition>>,
        group: &mut Vec<Rc<Definition>>,
    ) -> bool {
        let old = group.len();
        for key in self.discover.iter_mut().flat_map(|reads| reads.drain(..)) {
            if let Some(f) = pending.remove(&key) {
                group.push(f);
            }
        }
        group.len() != old
    }

    // A direct call and a selected method have the same SCC dependency.
    fn receiver_target(
        &mut self,
        g: &mut Graph,
        locals: &HashMap<*const Definition, Id>,
        owner: usize,
        method: &Rc<Definition>,
    ) -> Option<CallTarget> {
        self.reference_target(g, locals, owner, method, None, usize::from(!g.has_casts()))
    }

    fn reference_target(
        &mut self,
        g: &mut Graph,
        locals: &HashMap<*const Definition, Id>,
        owner: usize,
        f: &Rc<Definition>,
        at: Option<&Node>,
        direct: usize,
    ) -> Option<CallTarget> {
        if let Some(&id) = locals.get(&Rc::as_ptr(f)) {
            return Some(g.reference(id).into());
        }
        if let Some(seen) = &mut self.observed
            && let Some(&to) = self.ids.get(&Rc::as_ptr(f))
        {
            seen.push(to);
        }
        let Some(s) = self.scheme(f) else {
            self.defer(owner, Rc::as_ptr(f));
            return None;
        };
        Some(s.instantiate_target(g, at, direct))
    }

    fn scheme<'a>(&'a self, f: &'a Definition) -> Option<&'a Arc<Scheme>> {
        f.inferred
            .get()
            .or_else(|| self.preview.as_ref()?.get(&std::ptr::from_ref(f)))
    }

    fn defer(&mut self, owner: usize, target: *const Definition) {
        let Some(&to) = self.ids.get(&target) else {
            if let Some(requests) = &mut self.discover {
                requests.push(target);
            }
            self.waiting = true;
            self.blocker = match self.blocker {
                retry::Missing::Outside { .. } => retry::Missing::Outside { queued: true },
                _ => retry::Missing::Retry,
            };
            return;
        };
        self.requested = true;
        self.blocker.wait(to);
        if !self.edges[owner].contains(&to) {
            Rc::make_mut(&mut self.edges)[owner].push(to);
            self.changed = true;
        }
    }
}
