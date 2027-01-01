//! Interval inference and stack code for branching unary functions.
//! See Fresh.Interval.UnionFlow. Each function has a separate argument,
//! followed by its ordered value bindings. A read names a frame slot.
use crate::interval::Base;
use num_bigint::BigInt;
use serde::{Deserialize, Serialize};
use std::{fmt, sync::Arc};

pub mod action;
pub mod cases;
mod compact;
mod compile;

mod consumer;
pub mod demands;
#[cfg(feature = "syntax")]
pub(crate) mod dense;
pub mod format;
mod image;
mod infer;
mod mask;
mod numbers;
#[cfg(feature = "syntax")]
pub(crate) mod recognizer;
#[cfg(feature = "syntax")]
mod relocation;
mod shape;
mod short;
#[cfg(feature = "syntax")]
pub(crate) use relocation::Span;
mod specialize;
#[cfg(feature = "syntax")]
pub(crate) use specialize::Cache as BodyCache;
mod vm;

pub use consumer::{Consumer, Instance};
pub use image::{Entry, Executable, Image, LinkError, STRIDE, SWITCH};
pub use infer::{Signature, Union};
pub use mask::Nominal;
pub use numbers::{Arithmetic, Rational};
pub use vm::Outcome;
#[cfg(feature = "syntax")]
pub(crate) use vm::deferred;
#[cfg(feature = "syntax")]
pub(crate) use vm::{CallPlan, Memo, Step, WordPlan, handlers, lists, primitive};

/// The syntax reader assigns slots in declaration order. A scalar or
/// named value occupies one slot. Lists share their element storage.
#[derive(Clone, Copy, Default)]
#[cfg_attr(not(feature = "syntax"), allow(dead_code))]
pub(crate) enum Binding {
    #[default]
    Missing,
    Value(usize),
    List(ListSpan, Option<Union>),
}

// Script capture positions already are register numbers. Other module
// clients can remap them, skip positions or bind an annotated list.
#[derive(Clone, Copy)]
enum Bindings<'a> {
    Table(&'a [Binding]),
    #[cfg(feature = "syntax")]
    Identity(usize),
}

impl Bindings<'_> {
    fn get(self, pos: usize) -> Option<Binding> {
        match self {
            Self::Table(slots) => slots.get(pos).copied(),
            #[cfg(feature = "syntax")]
            Self::Identity(len) => (pos < len).then_some(Binding::Value(pos)),
        }
    }

    fn value(self, pos: usize) -> Result<usize, Error> {
        match self.get(pos) {
            Some(Binding::Value(slot)) => Ok(slot),
            _ => Err(Error::Unbound(pos)),
        }
    }
}

#[derive(Clone)]
pub struct Function<A = Box<action::Closed>> {
    pub bindings: Vec<Expr<A>>,
    pub body: Expr<A>,
}

#[derive(Clone, Debug)]
pub enum Expr<A = Box<action::Closed>> {
    Literal(Value),
    Action(A),
    Read(usize),
    /// A module binding by declaration position, resolved after all
    /// initializers have assigned their slots.
    Capture(usize),
    CapturedIndex(usize, Box<Expr<A>>),
    Call(usize, Box<Expr<A>>),
    Binary(Op, Box<Expr<A>>, Box<Expr<A>>),
    /// A shared numeric demand puts a lower bound on the operation,
    /// leaving the two inputs free to acquire a higher rank in a cycle.
    Numeric(Op, Base, Box<Expr<A>>, Box<Expr<A>>),
    Branch(Box<Expr<A>>, Box<Expr<A>>, Box<Expr<A>>),
    /// Ordered (test, result) pairs followed by a fallback. Equivalent to
    /// right-nested Branch, with constant host stack use per flat block.
    Select(Vec<(Expr<A>, Expr<A>)>, Box<Expr<A>>),
    Make(Arc<cases::Layout>, usize, Option<Box<Expr<A>>>),
    Case(Arc<cases::Plan>, Box<cases::Input<A>>),
    Index(ListSpan, Box<Expr<A>>),
    /// Publish the declared type, widening numeric values at the boundary.
    Ascribe(Union, Box<Expr<A>>),
    Display(Box<Expr<A>>),
    Format(Box<format::Format>, Box<Expr<A>>),
    Abort(Box<Expr<A>>),
}

/// Immutable scalar frame slots of a list. Only list construction writes
/// the elements. All indexed uses and aliases share this range.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ListSpan {
    pub start: usize,
    pub count: usize,
}

impl ListSpan {
    fn fits(self, available: usize) -> bool {
        self.count == 0
            || self
                .start
                .checked_add(self.count)
                .is_some_and(|end| end <= available)
    }

    fn slots<T>(self, frame: &[T]) -> Option<&[T]> {
        if self.count == 0 {
            return Some(&[]);
        }
        frame.get(self.start..self.start.checked_add(self.count)?)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Value {
    Num(
        #[serde(
            deserialize_with = "crate::mono::decimal",
            serialize_with = "crate::mono::write_decimal"
        )]
        BigInt,
    ),
    Bit(bool),
    Text(Arc<str>),
    Rat(Rational),
    /// Raw binary64 for lossless images, including negative zero.
    Float(u64),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Rational(Arithmetic),
    Real(Arithmetic),
    Eq,
    Less,
    Greater,
    Append,
    TextEq,
    TextLess,
    TextGreater,
}

#[derive(Debug)]
pub struct Program {
    // For a paged script this holds just the public entry. The map
    // supplies its private initializers and the portable full image.
    executable: Executable,
    #[cfg(feature = "syntax")]
    relocation: Option<Box<relocation::Map>>,
    signatures: Vec<infer::Profile>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    MissingTarget(usize),
    Case(crate::effect::nominal::Error),
    Unbound(usize),
    Inconsistent,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub function: usize,
    pub error: Error,
}

/// Script cells joined for inference before projecting a component.
/// Neither kind of constraint introduces an evaluation dependency.
#[derive(Default)]
pub(crate) struct Links {
    pub equal: Vec<(usize, usize)>,
    pub flow: Vec<(usize, usize)>,
}

impl Links {
    // Shape propagation and mask propagation use the same directed
    // edges. Only the shared weak positions also send values back.
    fn pairs(&self) -> impl Iterator<Item = ((usize, usize), bool)> + '_ {
        self.equal
            .iter()
            .map(|&edge| (edge, true))
            .chain(self.flow.iter().map(|&edge| (edge, false)))
    }
}

#[cfg(feature = "syntax")]
pub(crate) enum Preparation<'a> {
    Ready(Program),
    Pending(compile::Solved, Option<(&'a BodyCache, &'a mut BodyCache)>),
}

#[cfg(feature = "syntax")]
impl Preparation<'_> {
    pub(crate) fn inspect(&self, steps: &[Step]) -> Option<&compile::Solved> {
        let Self::Pending(solved, None) = self else {
            return None;
        };
        // Deferred bodies use the final image to check operand ranges.
        if steps.iter().any(|step| matches!(step, Step::Defer(_))) || !solved.ordered() {
            return None;
        }
        Some(solved)
    }

    pub(crate) fn link(self) -> Result<Program, Diagnostic> {
        match self {
            Self::Ready(code) => Ok(code),
            Self::Pending(solved, cache) => {
                let count = solved.public_count();
                solved.link(cache).map_err(|e| module_error(e, count))
            }
        }
    }
}

#[cfg(feature = "syntax")]
fn module_error(mut d: Diagnostic, count: usize) -> Diagnostic {
    if d.function >= count {
        d.function = 0;
    }
    d
}

impl Program {
    pub fn compile(functions: Vec<Function>) -> Result<Self, Diagnostic> {
        compile::compile(functions, None, None, Links::default(), None)
    }

    /// Compile with the additional interval constraints of role occurrences.
    /// Method bodies in the input have already been elaborated. Equalities
    /// and their effects on the public signatures are inferred per SCC.
    pub fn compile_with_demands(
        functions: Vec<Function>,
        scope: demands::Scope,
    ) -> Result<Self, Diagnostic> {
        let plan = demands::Plan::prepare(functions.len(), scope)?;
        compile::compile(functions, None, plan, Links::default(), None)
    }

    #[cfg(feature = "syntax")]
    pub(crate) fn closed(
        functions: Vec<Function>,
        bindings: &[Binding],
        links: Links,
        cache: Option<(&BodyCache, &mut BodyCache)>,
    ) -> Result<Self, Diagnostic> {
        Self::prepare_module(functions, bindings, links, cache)?.link()
    }

    #[cfg(feature = "syntax")]
    pub(crate) fn prepare_module<'a>(
        functions: Vec<Function>,
        bindings: &[Binding],
        links: Links,
        cache: Option<(&'a BodyCache, &'a mut BodyCache)>,
    ) -> Result<Preparation<'a>, Diagnostic> {
        let module = (!bindings.is_empty()).then_some(Bindings::Table(bindings));
        Self::prepare_slots(functions, module, links, cache)
    }

    #[cfg(feature = "syntax")]
    pub(crate) fn prepare_script<'a>(
        functions: Vec<Function>,
        links: Links,
        cache: Option<(&'a BodyCache, &'a mut BodyCache)>,
    ) -> Result<Preparation<'a>, Diagnostic> {
        let count = functions[0].bindings.len();
        let module = (count != 0).then_some(Bindings::Identity(count));
        Self::prepare_slots(functions, module, links, cache)
    }

    #[cfg(feature = "syntax")]
    fn prepare_slots<'a>(
        functions: Vec<Function>,
        module: Option<Bindings<'_>>,
        links: Links,
        mut cache: Option<(&'a BodyCache, &'a mut BodyCache)>,
    ) -> Result<Preparation<'a>, Diagnostic> {
        #[cfg(test)]
        Self::trace_input(&functions, module, &links);
        if let Some((old, next)) = cache.as_mut()
            && next.try_straight
            && let Some(program) = specialize::straight::compile(&functions, &links, old, next)
        {
            return Ok(Preparation::Ready(program));
        }
        let count = functions.len();
        let solved = compile::solve(
            functions,
            module,
            None,
            links,
            if cache.is_some() {
                compile::Mode::Incremental
            } else {
                compile::Mode::Script
            },
        )
        .map_err(|d| module_error(d, count))?;
        Ok(Preparation::Pending(solved, cache))
    }

    /// Split the entry's initializers even in modules with no captures.
    /// Preserve their private addresses for source diagnostics.
    #[cfg(all(feature = "syntax", test))]
    pub(crate) fn module(
        functions: Vec<Function>,
        bindings: &[Binding],
    ) -> Result<Self, Diagnostic> {
        compile::compile(functions, Some(bindings), None, Links::default(), None)
    }

    #[cfg(feature = "syntax")]
    pub(crate) fn shared(
        fresh: &[Expr],
        spans: &[Span],
        old: &BodyCache,
        next: &mut BodyCache,
    ) -> Option<Self> {
        specialize::straight::shared(fresh, spans, old, next)
    }

    #[cfg(all(feature = "syntax", feature = "pdf", not(target_family = "wasm")))]
    pub(crate) fn from_print_image(input: &[u8], count: usize) -> Option<Self> {
        let image = Image::load_print(input)?;
        if count != image.initializers {
            return None;
        }
        Some(Self {
            executable: image.link().ok()?,
            relocation: None,
            signatures: Vec::new(),
        })
    }

    pub fn image(&self) -> &Image {
        &self.absolute().0
    }

    pub fn into_image(self) -> Image {
        self.into_absolute().0
    }

    fn absolute(&self) -> &Executable {
        #[cfg(feature = "syntax")]
        if let Some(map) = &self.relocation {
            return map.export();
        }
        &self.executable
    }

    fn into_absolute(self) -> Executable {
        #[cfg(feature = "syntax")]
        if let Some(map) = self.relocation {
            return map.into_export();
        }
        self.executable
    }

    pub fn signature(&self, i: usize) -> Option<Signature> {
        self.signatures.get(i)?.scalar()
    }

    /// All columns share the same input bound. The first is private
    /// for nominal results, followed by parameters in declaration order.
    pub fn projections(&self, i: usize) -> Option<&[Signature]> {
        Some(self.signatures.get(i)?.columns())
    }
}

impl Value {
    pub fn kind(&self) -> Base {
        match self {
            Self::Num(_) => Base::Int,
            Self::Bit(_) => Base::Bool,
            Self::Text(_) => Base::Str,
            Self::Rat(_) => Base::Rat,
            Self::Float(_) => Base::Float,
        }
    }
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Num(n) => n.fmt(f),
            Self::Bit(b) => b.fmt(f),
            Self::Text(s) => s.fmt(f),
            Self::Rat(q) => q.fmt(f),
            Self::Float(bits) => numbers::display(f64::from_bits(*bits), f),
        }
    }
}

impl Op {
    fn types(self) -> (Base, Base) {
        match self {
            Self::Add | Self::Sub | Self::Mul => (Base::Int, Base::Int),
            Self::Div => (Base::Int, Base::Rat),
            Self::Rational(op) => (Base::Rat, op.output(Base::Rat)),
            Self::Real(op) => (Base::Float, op.output(Base::Float)),
            Self::Eq | Self::Less | Self::Greater => (Base::Int, Base::Bool),
            Self::Append => (Base::Str, Base::Str),
            Self::TextEq | Self::TextLess | Self::TextGreater => (Base::Str, Base::Bool),
        }
    }
}

#[derive(Debug, Serialize, Deserialize)]
enum Instruction {
    Push(Value),
    Action(Box<action::Closed>),
    Load(usize),
    Capture(usize),
    CapturedIndex(ListSpan),
    /// Index in the current monomorphic entry's ordered call operands.
    Invoke(usize),
    Make {
        owner: usize,
        tag: usize,
    },
    Dispatch {
        owner: usize,
        start: usize,
        count: usize,
    },
    Op(Op),
    Cast(Base),
    JumpUnless(usize),
    Jump(usize),
    Index(ListSpan),
    Display,
    Stop,
    Return,
    Format(Box<format::Format>),
}
