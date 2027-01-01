//! A checked source program in register form. Register zero of a function
//! holds its closure. Parameter i lives at i+1. A destination also names
//! the height to which evaluation temporaries can be discarded.
use super::super::{Host, RunError, effects::Catalog, host};
use super::{Check, Facts, Link, Node, Prelude, Source};
use crate::recursive::branch::{Arithmetic, Union, Value, format::Format};
use crate::{effect::call::Permission, interval::Base};
#[cfg(not(target_family = "wasm"))]
use serde::{Deserialize, Serialize};
use std::sync::Arc;

mod builtin;
use builtin::Builtin;
mod columns;
mod compile;
mod debug;
pub use debug::DebugProgram;
pub use machine::{DebugFrame, DebugStop, DebugValue};
#[cfg(not(target_family = "wasm"))]
mod image;
mod linear;
mod machine;
mod real;
mod series;
mod terminal;
mod value;

/// Owned code and constants, with no stack, handler or host state. Safe
/// to run more than once with different arguments or depth budgets.
#[derive(Default)]
#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
pub(super) struct Program {
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    ssa: machine::PlanCache,
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    graph: machine::Graph,
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    ranges: machine::RangeCache,
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    walks: machine::WalkCache,
    code: Vec<Instr>,
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    rules: Vec<Arc<crate::recursive::branch::recognizer::Rule>>,
    bytes: Option<Arc<Structure>>,
    conversions: Vec<Shape>,
    widths: Vec<Width>,
    initial: Vec<Option<Shape>>,
    ports: Vec<Port>,
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    terminals: terminal::Table,
    plans: Vec<columns::Plan>,
    transfers: Vec<linear::Transfer>,
    constants: Vec<Value>,
    functions: Vec<Function>,
    reentries: rustc_hash::FxHashSet<(usize, u32)>,
    globals: usize,
    parents: Vec<u64>,
    permissions: Vec<Permission>,
    // The same structural label can have a different grant at every
    // parameter. Entries are indexed by that parameter's permission.
    tag_permissions: TagPermissions,
    handlers: Vec<Handler>,
    operands: Vec<Src>,
    formats: Vec<Format>,
    // Separate layout identities survive different construction sites
    // and round trips. Equality of instances observes Arc identity.
    layouts: Vec<Arc<Structure>>,
    products: Vec<Product>,
    tags: Vec<Arc<Tag>>,
    list_comparison: Option<u32>,
    cases: Vec<TagCase>,
    family_count: usize,
    updates: Vec<Vec<PathItem>>,
    projections: Vec<Projection>,
}

#[derive(Clone)]
#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
enum GrantKey {
    Tag(Arc<str>),
    Field(Arc<str>),
    Index(usize),
}

type PayloadGrants = Box<[(GrantKey, usize)]>;
type TagPermissions = rustc_hash::FxHashMap<usize, PayloadGrants>;

impl super::Program {
    pub(super) fn compile(
        lib: &Prelude,
        root: &Node,
        source: Source<'_>,
        facts: &Facts,
        catalog: Option<&Catalog>,
    ) -> Check<Self> {
        compile::script(lib, root, source, facts, catalog, None).map(Self)
    }

    /// Execute from a fresh root without evaluating a reference Script.
    pub fn run(&self, depth: usize) -> Result<Vec<u8>, RuntimeError> {
        machine::execute::<false>(&self.0, depth, &mut Report::default(), None)
    }

    /// Commit individual writes for ordinary entry execution. A broken
    /// pipe can leave a partial write, so stop at that exact instruction.
    pub fn run_to(
        &self,
        out: &mut impl std::io::Write,
        depth: usize,
    ) -> Result<(), super::super::RunError> {
        self.run_with_args(out, depth, Host::Preview, &[])
    }

    /// Only an explicit host may grant ambient capabilities. Each
    /// invocation owns fresh resources, even when the image is shared.
    pub fn run_with_args(
        &self,
        out: &mut impl std::io::Write,
        depth: usize,
        host: Host,
        args: &[String],
    ) -> Result<(), RunError> {
        self.invoke(out, depth, host, args)
    }

    // Erase the writer before entering the interpreter. A generic call
    // from another crate would otherwise instantiate the VM there too.
    #[inline(never)]
    fn invoke(
        &self,
        out: &mut dyn std::io::Write,
        depth: usize,
        host: Host,
        args: &[String],
    ) -> Result<(), RunError> {
        let mut invocation = terminal::Invocation::new(out, host, args);
        let result = machine::execute::<false>(
            &self.0,
            depth,
            &mut Report::default(),
            Some(&mut invocation),
        );
        invocation.finish(result)
    }

    /// Collect counters separately so normal dispatch does not update them.
    pub fn observe(&self, depth: usize) -> Result<(Vec<u8>, Report), RuntimeError> {
        let mut report = Report::default();
        let bytes = machine::execute::<true>(&self.0, depth, &mut report, None)?;
        Ok((bytes, report))
    }

    /// Compare the real execution path with observe(), which retains
    /// every individual request and its original handler identity.
    #[doc(hidden)]
    pub fn evaluate_ssa(&self, depth: usize) -> Result<(Vec<u8>, Report), RuntimeError> {
        let mut report = Report::default();
        let bytes = machine::execute::<false>(&self.0, depth, &mut report, None)?;
        Ok((bytes, report))
    }

    pub fn instructions(&self) -> usize {
        self.0.code.len()
    }
}

#[cfg(all(feature = "jit", target_pointer_width = "64"))]
#[derive(Clone, Copy, Default, Debug)]
pub struct WalkNative {
    /// Completed portable walk instructions in this invocation.
    pub interpreted: usize,
    pub builds: usize,
    pub build_nanos: u128,
    pub code_bytes: usize,
    pub calls: usize,
    pub steps: usize,
    pub resumed: usize,
    pub cuts: usize,
    pub misses: usize,
    /// Actual decoder calls, including those in discarded attempts.
    pub decoded: usize,
    /// Projections read directly by a completed native traversal.
    pub replayed: usize,
    /// An exhausted or divergent projection sequence required a fresh read.
    pub restarts: usize,
}

#[derive(Default, Debug)]
pub struct Report {
    pub ssa_steps: usize,
    /// Successful lowerings and rebindings, including later arithmetic failures.
    pub ssa_plan_builds: usize,
    pub ssa_plan_hits: usize,
    pub ssa_native_steps: usize,
    /// Successful code builds and reuses, including calls that later roll back.
    pub ssa_native_builds: usize,
    pub ssa_native_hits: usize,
    /// Cranelift construction through finalization, only on successful misses.
    pub ssa_native_build_nanos: u128,
    /// Generated function bodies, excluding page rounding and module metadata.
    pub ssa_native_code_bytes: usize,
    pub ssa_requests: usize,
    /// Requests that returned from the handler instead of resuming.
    pub ssa_stops: usize,
    pub ssa_rollbacks: usize,
    /// Recursive walk kernels. A miss here can still finish in the portable walk.
    #[cfg(all(feature = "jit", target_pointer_width = "64"))]
    pub walk_native: WalkNative,

    #[cfg(test)]
    range_advances: usize,
    #[cfg(test)]
    tree_folds: usize,
    #[cfg(test)]
    pair_reads: usize,
    #[cfg(test)]
    indexed_loads: usize,
    #[cfg(test)]
    pair_maps: usize,
    #[cfg(test)]
    walks: usize,
    #[cfg(test)]
    walk_hits: usize,
    #[cfg(test)]
    walk_sends: usize,
    #[cfg(test)]
    walk_cuts: usize,
    #[cfg(test)]
    wide_folds: usize,
    #[cfg(test)]
    rebuilt: usize,
    #[cfg(test)]
    batched_tails: usize,
    #[cfg(test)]
    finished_suffixes: usize,
    pub calls: usize,
    /// Calls entered with the copyable register representation.
    pub direct: usize,
    /// Saturated calls consuming their inputs in the caller's window.
    pub primitives: usize,
    /// Strict calls writing an unprotected window directly.
    pub strict_calls: usize,
    /// Tuples delivered directly to their destructuring continuations.
    pub tuple_windows: usize,
    /// Private variant results sent straight to a matching arm.
    pub tag_windows: usize,
    /// Pure scalar calls which completed in a copyable register window.
    pub numeric_calls: usize,
    /// Scalar calls already inside another private word window.
    pub nested_numeric: usize,
    /// Binary64 entries using numbered operands.
    pub real_plans: usize,
    /// Checked numeric plans, including repeated steps of a pure traversal.
    pub callback_plans: usize,
    /// Elements that reused the same validated callback environment.
    pub repeated_steps: usize,
    /// Elements committed together from a guarded numeric callback.
    pub grouped_steps: usize,
    /// Grouped steps executed by the optional native back end.
    pub native_steps: usize,
    /// Grouped steps covered by exact sums or proven bounds.
    pub certified_steps: usize,
    /// Grouped steps reading packed operands without intermediate columns.
    pub streamed_steps: usize,
    /// Streamed steps sharing a checked rounding interval.
    pub rounded_steps: usize,
    /// List elements represented by the start and length of a translated range.
    pub range_elements: usize,
    /// Iterations returning silently throughout a checked integer interval.
    pub silent_steps: usize,
    /// Numeric predicates checked on every item before committing a for loop.
    pub checked_steps: usize,
    /// Complete iterations committed by an integer range with local state.
    pub local_steps: usize,
    /// Subset of local_steps committed after a VM iteration returned normally.
    pub resumed_steps: usize,
    #[cfg(test)]
    table_steps: usize,
    /// Local steps executed by the optional native back end.
    pub local_native_steps: usize,
    /// Transfers to Step with the first uncommitted item still pending.
    pub local_stops: usize,
    /// Sequential fold elements evaluated as unboxed transitions.
    pub reduced: usize,
    /// Sequential map elements appended after checked scalar calls.
    pub mapped: usize,
    /// Transfers at the first instruction requiring general values.
    pub expansions: usize,
    pub tails: usize,
    pub max_returns: usize,
    pub max_registers: usize,
    pub closures: usize,
    pub delayed_resumes: usize,
    pub forced_resumes: usize,
    pub requests: usize,
    pub indexed: usize,
    pub scanned: usize,
    pub forwarded: usize,
    pub captures: usize,
    /// Capture used storage released by a previous last reader.
    pub recycled: usize,
    /// A resumption moved its registers from a unique packet.
    pub consumed: usize,
    pub saved_registers: usize,
    pub resumes: usize,
    /// Direct one-shot replies that removed the selected shallow handler.
    pub shallow_resumes: usize,
    pub restored_registers: usize,
    pub reused_lists: usize,
    pub copied_items: usize,
    pub batch_elements: usize,
    pub batch_fallbacks: usize,
    pub in_place: usize,
    /// An immediate transfer also saved a packet for later readers.
    pub forked: usize,
    pub max_marks: usize,
    pub tail_resumes: usize,
    pub skipped_registers: usize,
    /// Operation, handler table, installation number. Reinstalling a
    /// captured delimiter preserves its original installation number.
    pub chosen: Vec<(usize, usize, usize)>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum RuntimeError {
    Invalid,
    Depth,
    Unhandled(usize),
    Abort(Arc<str>),
}

impl std::fmt::Display for RuntimeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Invalid => f.write_str("invalid CPS program"),
            Self::Depth => f.write_str("call depth exceeded (adjust with --depth N)"),
            Self::Unhandled(k) => write!(f, "unhandled CPS operation {k}"),
            Self::Abort(message) => f.write_str(message),
        }
    }
}

type Run<T> = Result<T, RuntimeError>;
use RuntimeError::Invalid;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
enum Src {
    Local(u32),
    // The remaining instructions on this path cannot read this slot.
    Take(u32),
    Shot(u32),
    CapturedShot(u32),
    Up(u32),
    // Reuse the current lexical environment with another label.
    Peer(u32),
    Global(u32),
    Const(u32),
    Function(u32),
    Operation(u32),
    Constructor(u32),
    Minimum(Base),
    Small(i32),
    Bit(bool),
    Unit,
}

// Arguments and captures use one flat pool. It contains references to
// already evaluated values and no computations with hidden effects.
#[derive(Clone, Copy, Debug, Default)]
#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
struct Args {
    first: u32,
    count: u32,
}

#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
struct Width {
    owner: Src,
    inputs: Args,
    lower: Union,
    slot: usize,
    shared: bool,
}

impl Args {
    #[inline]
    fn slice(self, p: &Program) -> &[Src] {
        &p.operands[self.first as usize..self.first as usize + self.count as usize]
    }
}

#[derive(Clone, Copy, Debug)]
#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
enum Entry {
    Code,
    Primitive(Builtin),
    /// First force of a suspended argument under this handler table.
    Handle(usize),
    /// If the only capture is a continuation, it accepts this constant.
    Reply(Src),
    /// Full constructor call with no conversions or guards.
    Structure(usize),
    /// Positional product packaged by its transparent enum constructor.
    Variant(u32),
    Ordered(Ordered),
}

#[derive(Clone, Copy, Debug)]
#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
struct Ordered {
    empty: u32,
    node: u32,
    op: MapOp,
}

#[derive(Clone, Copy, Debug)]
#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
enum MapOp {
    Get { nil: u32, just: u32 },
    Insert,
    Put,
    Remove,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
enum Edge {
    #[default]
    Ordinary,
    Invoke,
    Dispatch,
    Conditional,
    Scalar,
}

#[derive(Debug, Clone, Copy, Default)]
struct CallMode {
    tail: bool,
    edge: Edge,
}

#[derive(Debug, Clone, Copy)]
#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
enum Depth {
    // Each recursive scalar entry, including tail calls.
    Closed,
    // Lifted scalar cases and ordinary shared bodies.
    Separate,
    // The reply expression can itself be intercepted.
    Reply,
    // A shared body that can jump to itself with a live result.
    Shared,
    // The checker identified an open loop and its forms of re-entry.
    Open(super::facts::Reentry),
}

#[derive(Debug)]
#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
struct Function {
    pc: usize,
    arity: usize,
    // Captures precede the numeric slots supplied at a use site.
    lexical: usize,
    delayed: u64,
    records: u64,
    charged: bool,
    strict: Option<u32>,
    numeric: bool,
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    real: std::sync::OnceLock<Option<Box<real::Plan>>>,
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    rebuild: std::sync::OnceLock<Option<Box<machine::RebuildPlan>>>,
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    helper: std::sync::OnceLock<Option<Box<linear::Dispatch>>>,
    group: usize,
    depth: Depth,
    erased: u64,
    single_force: bool,
    entry: Entry,
    next: Option<u32>,
    lists: Vec<(usize, Shape)>,
    grants: usize,
}

const SCALAR: u32 = u32::MAX;

impl Function {
    #[inline]
    fn enter(&self, p: &Program, id: u32, root: Option<u32>, mode: CallMode) -> (usize, u32) {
        // A call from a closed scalar body stays in that representation
        // throughout its closed dependencies. An open instance of the
        // same source function still uses its own depth convention.
        if mode.edge == Edge::Scalar || root == Some(SCALAR) {
            return (1, SCALAR);
        }
        // For an escaped function, the first invocation can itself be
        // the source site used for all later recursive invocations.
        const DISPATCH: u32 = u32::MAX - 1;
        if mode.edge == Edge::Dispatch {
            return (usize::from(root == Some(DISPATCH)), DISPATCH);
        }
        if mode.edge == Edge::Invoke {
            return (1, id);
        }
        let tail = mode.tail;
        if self.charged && matches!(self.depth, Depth::Closed) {
            return (1, id);
        }
        match self.depth {
            Depth::Shared => return (usize::from(!tail || root != Some(id)), id),
            Depth::Separate | Depth::Reply => return (1, id),
            _ => (),
        }
        let parent = root.filter(|&r| r != DISPATCH && p.functions[r as usize].group == self.group);
        let root = parent.unwrap_or(id);
        let charge = self.charged
            && match self.depth {
                Depth::Closed | Depth::Shared | Depth::Separate | Depth::Reply => true,
                Depth::Open(edge) => parent == Some(id) && edge.invoke && (!tail || !edge.jump),
            };
        (usize::from(charge), root)
    }
}

#[derive(Debug, Default)]
#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
struct Handler {
    owner: Option<usize>,
    arms: Vec<Arm>,
    normal: usize,
}

#[derive(Debug)]
#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
struct Arm {
    operation: usize,
    pc: usize,
    keep: bool,
    transfer: Option<u32>,
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    shallow: Option<Box<linear::Shallow>>,
}

#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
struct TagComparison {
    function: u32,
    fields: Box<[Arc<str>]>,
}
#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
struct Tag {
    comparison: Option<Box<TagComparison>>,
    named: Box<[(Arc<str>, Option<usize>)]>,
    error: Option<usize>,
    name: Arc<str>,
    grants: Box<[Option<usize>]>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
pub(super) enum Shape {
    Record(Arc<[Field]>),
    Variant(Arc<[(Arc<str>, Shape)]>),
    Structure(Arc<[Option<Shape>]>),
    Callback(u32),
    Reference(Arc<Shape>),
    Number(Base),
    Dense(Base),
    List(Arc<Shape>),
    Tuple(Arc<[Option<Shape>]>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
pub(super) struct Field {
    name: Arc<str>,
    optional: bool,
    shape: Option<Shape>,
}

#[derive(Default)]
#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
struct Port {
    argument: Option<Shape>,
    reply: Option<Shape>,
}

#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
enum PathItem {
    Key(Arc<str>),
    Index(Src),
}

#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
struct Structure {
    name: Arc<str>,
    keys: Vec<Arc<str>>,
    positional: bool,
    grants: Vec<Option<usize>>,
    debug_via: Option<usize>,
    equality: Option<Vec<usize>>,
    comparison: Option<u32>,
    traversal: Option<Vec<usize>>,
}

impl Structure {
    fn field(&self, name: &str) -> Run<usize> {
        self.keys
            .iter()
            .position(|s| s.as_ref() == name)
            .ok_or(Invalid)
    }
}

#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
enum Product {
    Text(Args),
    Struct(usize, Args),
    Tuple(Args),
    List(Vec<(Src, bool)>),
    Record(Vec<(Option<Arc<str>>, Src)>),
}

#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
enum Projection {
    IsRecord,
    Item(usize),
    FromEnd(usize),
    Rest(usize, usize),
    Named(Arc<str>),
    Has(Arc<str>),
    Length,
}

#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
struct TagCase {
    name: Arc<str>,
    payload: Option<u32>,
    private: bool,
}

// An instruction either produces a value in its destination, transfers
// control to another statement, or enters a function / delimited action.
#[derive(Clone, Copy, Debug)]
#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
enum Instr {
    Copy(u32, Src),
    Publish(u32, Src),
    Unless(Src, usize),
    Case(Src, u32, usize),
    Gather(u32, Args),
    Recognize(u32, Src, u32),
    Jump(usize),
    Binary(u32, Arithmetic, Src, Src),
    Not(u32, Src),
    Closure(u32, u32, Args),
    SelectWidths(u32, Src, Args),
    Sibling(u32, Src, u32),
    Argument(u32, Src, Src, bool),
    Primitive(u32, Builtin, Args, u32),
    Call {
        dest: u32,
        function: Src,
        args: Args,
        tail: bool,
        edge: Edge,
    },
    Return(Src),
    Enter(usize, u32),
    Label(u32),
    Addressed(u32, usize, Src, Src),
    Leave(Src),
    Send(u32, usize, Src),
    Throw(u32, Src),
    Forward(u32, usize, usize),
    Write(Src, bool),
    Format(u32, Src, Option<u32>),
    Cast(u32, Src, u32),
    Width(u32, u32),
    Widen(u32, Src, Src, bool),
    Build(u32, u32),
    Tag(u32, u32, Option<Src>),
    Unpack(u32, Src, u32),
    Project(u32, Src, u32),
    Index(u32, Src, Src),
    Range(u32, Src, Src, bool),
    OpenRange(u32, Src, bool),
    Batch(u32),
    Bounds,
    Reduce(Src, u32),
    Map(Src, u32),
    Step(u32, Src, Src, usize),
    Replace(u32, Src),
    Push(u32, Src),
    Open(u32, Src),
    Load(u32, Src),
    Store(Src, Src, u32),
    Patch(u32, Src, Src, u32),
    Close(usize),
    Missing,
    End,
    ListCase(u32, Src, ListTest, usize),
    // Position, row-major literal operands, fields per row, end.
    StepFields(u32, Args, u32, usize),
}

#[derive(Clone, Copy, Debug)]
#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
enum ListTest {
    Exact(u32),
    AtLeast(u32),
    HeadTail,
}
