//! Repeated numeric calls over a rectangular iteration space. This
//! path has no access to the VM or to a continuation while it runs.
use super::*;
use batch::Source;
use direct::Word;
use std::borrow::Cow;

#[cfg(all(feature = "jit", target_pointer_width = "64"))]
mod cycles;
mod exact;
mod gather;
mod loops;
mod lower;
#[cfg(all(feature = "jit", target_pointer_width = "64"))]
pub(super) mod native;
mod nested;
mod paired;
mod portable;
mod stateful;
pub(super) use stateful::Cache as LocalCache;
pub(in super::super) use stateful::RangeCache;

type Slot = u8;

// Carried fields are the first nodes in a fold. Compute all outputs
// from the old fields before exposing any of them to the next item.
const MAX_FIELDS: usize = 4;
type State = [i64; MAX_FIELDS];

fn scalar(value: i64) -> State {
    let mut state = [0; MAX_FIELDS];
    state[0] = value;
    state
}

// An early exit may make even a very large source cheap. Limit each
// speculative materialization to 32 MiB, including the private output.
pub(super) const MAX_CELLS: usize = 1 << 22;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Int,
    Real,
    Bit,
}

impl Kind {
    fn base(self) -> Base {
        match self {
            Self::Int => Base::Int,
            Self::Real => Base::Float,
            Self::Bit => Base::Bool,
        }
    }

    fn of(value: Word) -> Option<Self> {
        match value {
            Word::Int(_) => Some(Self::Int),
            Word::Float(_) => Some(Self::Real),
            Word::Bit(_) => Some(Self::Bit),
            _ => None,
        }
    }

    fn unpack(self, x: i64) -> Word {
        match self {
            Self::Int => Word::Int(x),
            Self::Real => Word::Float(x as u64),
            Self::Bit => Word::Bit(x != 0),
        }
    }

    fn pack(self, v: Word) -> Option<i64> {
        match (self, v) {
            (Self::Int, Word::Int(x)) => Some(x),
            (Self::Real, Word::Float(x)) => Some(x as i64),
            (Self::Bit, Word::Bit(x)) => Some(i64::from(x)),
            _ => None,
        }
    }
}

#[derive(Clone, PartialEq, Eq)]
struct Kernel {
    nodes: Vec<Node>,
    outputs: SmallVec<[Slot; 2]>,
    fold: bool,
    counts: (usize, usize),
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Node {
    op: Expr,
    kind: Kind,
    uses: Uses,
    // Can binary64 bits from this node reach a result via selections
    // alone? Arithmetic and comparisons never observe a NaN payload.
    exposed: bool,
}

// Data dependencies are shared by portable scheduling and native
// code motion. The seed changes in the inner loop of each reduction.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Uses {
    row: bool,
    item: bool,
    seed: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Expr {
    Seed(Slot),
    Item,
    Row,
    Column(u8),
    Capture(u8),
    Fixed(i64),
    Binary(Arithmetic, Slot, Slot),
    DivideInt(real::IntegerDivision, Slot, Slot),
    Math(real::FloatMethod, Slot, Slot),
    Float(Slot),
    Not(Slot),
    Choose(Slot, Slot, Slot),
    Check(Slot, bool),
}

impl Expr {
    fn visit(self, mut add: impl FnMut(Slot)) {
        match self {
            Self::Binary(_, x, y) | Self::DivideInt(_, x, y) | Self::Math(_, x, y) => {
                add(x);
                add(y)
            }
            Self::Choose(c, x, y) => {
                add(c);
                add(x);
                add(y)
            }
            Self::Check(c, _) | Self::Float(c) | Self::Not(c) => add(c),
            _ => (),
        }
    }
}

enum Axis<'a> {
    Range(i64),
    Values(Cow<'a, [i64]>),
}

struct Grid<'a> {
    rows: Axis<'a>,
    cols: Axis<'a>,
    columns: SmallVec<[Cow<'a, [i64]>; 2]>,
    height: usize,
    width: usize,
}

impl<'a> Axis<'a> {
    fn prepare(source: &Source<'a>, start: usize, len: usize) -> Option<(Self, Kind)> {
        match source {
            Source::Range(first) => {
                let lo = first.checked_add(i64::try_from(start).ok()?)?;
                lo.checked_add(i64::try_from(len.checked_sub(1)?).ok()?)?;
                Some((Self::Range(lo), Kind::Int))
            }
            Source::Words(xs) | Source::Reals(xs) | Source::Bits(xs) => Some((
                Self::Values(Cow::Borrowed(xs.get(start..start + len)?)),
                match source {
                    Source::Reals(_) => Kind::Real,
                    Source::Bits(_) => Kind::Bit,
                    _ => Kind::Int,
                },
            )),
            Source::Flat(..) => {
                let kind = Kind::of(source.word(start)?)?;
                let mut values = Vec::new();
                values.try_reserve_exact(len).ok()?;
                for i in start..start + len {
                    values.push(kind.pack(source.word(i)?)?);
                }
                Some((Self::Values(Cow::Owned(values)), kind))
            }
        }
    }
}

impl Kernel {
    // A map's optional second output is a write-enable bit. A fold's
    // outputs are all carried fields.
    fn mask(&self) -> Option<Slot> {
        if self.fold {
            None
        } else {
            self.outputs.get(1).copied()
        }
    }

    fn carried(&self) -> usize {
        if self.fold { self.outputs.len() } else { 0 }
    }

    fn result(&self) -> Kind {
        self.nodes[self.outputs[0] as usize].kind
    }

    fn arguments(&self, words: &[Word; real::SLOTS]) -> Option<[i64; real::SLOTS]> {
        let mut env = [0; real::SLOTS];
        for node in &self.nodes {
            if let Expr::Capture(i) = node.op {
                env[i as usize] = node.kind.pack(words[i as usize])?;
            }
        }
        Some(env)
    }
}

#[derive(Default)]
pub(super) struct Engine {
    paired: paired::Cache,
    templates: Vec<nested::Template>,
    addresses: gather::Positions,
    portable: portable::Workspace,
    columns: exact::Columns,
    #[cfg(all(feature = "jit", target_pointer_width = "64"))]
    native: native::Cache,
    #[cfg(all(feature = "jit", target_pointer_width = "64"))]
    pub(super) tails: super::direct::integer::Cache,
    #[cfg(all(feature = "jit", target_pointer_width = "64"))]
    pub(super) cycles: cycles::Cache,
    #[cfg(all(feature = "jit", target_pointer_width = "64"))]
    pub(super) lists: cycles::lists::Cache,
}

pub(super) struct Completed {
    pub result: V,
    pub calls: usize,
    pub tails: usize,
    pub route: Route,
}

#[derive(Clone, Copy)]
pub(super) enum Route {
    Portable,
    Streamed(usize),
    #[cfg(all(feature = "jit", target_pointer_width = "64"))]
    Native,
    Certified,
}

impl Route {
    pub(super) fn count(self, report: &mut Report, n: usize) {
        match self {
            Self::Portable => (),
            Self::Streamed(parallel) => {
                report.streamed_steps += n;
                report.rounded_steps += parallel;
            }
            #[cfg(all(feature = "jit", target_pointer_width = "64"))]
            Self::Native => report.native_steps += n,
            Self::Certified => report.certified_steps += n,
        }
    }
}

impl Engine {
    pub(super) fn traverse(
        &mut self,
        plan: &real::Guarded,
        words: &[Word; real::SLOTS],
        source: &Source,
        done: usize,
        remaining: usize,
        seed: Option<Word>,
        prefix: Option<&std::collections::VecDeque<V>>,
    ) -> Option<Completed> {
        if (prefix.is_some() || matches!(source, Source::Flat(..)))
            && done.checked_add(remaining)? > MAX_CELLS
        {
            return None;
        }
        let (cols, item) = Axis::prepare(source, done, remaining)?;
        let grid = Grid {
            columns: SmallVec::new(),
            rows: Axis::Range(0),
            cols,
            height: 1,
            width: remaining,
        };
        let init = match seed {
            Some(v) => Some(Kind::of(v)?),
            None => None,
        };
        let code = Kernel::lower(plan, words, init, item, None)?;
        let mut output = Vec::new();
        if let Some(xs) = prefix {
            if xs.len() != done {
                return None;
            }
            let kind = code.result();
            output
                .try_reserve_exact(done.checked_add(remaining)?)
                .ok()?;
            for x in xs {
                output.push(kind.pack(Word::number(x)?)?);
            }
        }
        let env = code.arguments(words)?;
        let start = if let Some(k) = init {
            k.pack(seed?)?
        } else {
            0
        };
        self.flat(&code, &grid, &env, scalar(start), output, false)
    }

    fn flat(
        &mut self,
        code: &Kernel,
        grid: &Grid,
        env: &[i64; real::SLOTS],
        start: State,
        mut output: Vec<i64>,
        prepend: bool,
    ) -> Option<Completed> {
        // FrontSelection.preserve. Only the private copy of the
        // initial list changes order. Visit source rows as usual.
        if prepend {
            debug_assert!(code.mask().is_some());
            output.reverse();
        }
        let series = self.columns.describe(code, grid, env, &output);
        let (acc, route) = self.run(code, grid, env, start, &mut output, series.as_ref())?;
        let result = match code.carried() {
            0 => {
                if prepend {
                    output.reverse();
                }
                let list = V::packed(code.result().base(), output, None);
                let _ = self.columns.record(&list, series, code, grid, env);
                list
            }
            1 => code.result().unpack(acc[0]).expand(),
            n => V::components(
                code.nodes[..n]
                    .iter()
                    .zip(acc)
                    .map(|(node, x)| node.kind.unpack(x).expand())
                    .collect(),
            ),
        };
        Some(Completed {
            result,
            calls: code.counts.0.checked_mul(grid.width)?,
            tails: code.counts.1.checked_mul(grid.width)?,
            route,
        })
    }

    fn run(
        &mut self,
        code: &Kernel,
        grid: &Grid,
        env: &[i64; real::SLOTS],
        start: State,
        output: &mut Vec<i64>,
        series: Option<&exact::Series>,
    ) -> Option<(State, Route)> {
        if let Some(final_state) = self.columns.fold(code, grid, env, start) {
            return Some((final_state, Route::Certified));
        }
        if let Some(ok) = portable::check(code, grid, env) {
            // AllRows.replay. A failed check publishes no partial state.
            return ok.then_some((start, Route::Streamed(0)));
        }
        if code.fold
            && let Some(result) = portable::fields(code, grid, start, &self.columns)
        {
            return Some(result);
        }
        if grid.height > 1 && portable::fill_grid(code, grid, env, output).is_some() {
            return Some((start, Route::Portable));
        }
        // A direct numeric threshold can select four rows at once,
        // including the original payload bits. Try this before generating
        // a scalar branch and cursor update for every row.
        #[cfg(all(feature = "jit", target_arch = "x86_64"))]
        if code.mask().is_some()
            && portable::compact::prefer_wide(code, grid, env, output).is_some()
        {
            return Some((start, Route::Portable));
        }
        #[cfg(all(feature = "jit", target_pointer_width = "64"))]
        if let Some(native) = self.native.get(code, grid) {
            return Some((native.run(grid, env, start, output)?, Route::Native));
        }
        if let Some(series) = series
            && series.fill(output).is_some()
        {
            return Some((start, Route::Portable));
        }
        if let Some((op, inputs)) = self.columns.operands(code, grid, env) {
            output.try_reserve_exact(grid.width).ok()?;
            portable::map(op, inputs, output);
            return Some((start, Route::Portable));
        }
        Some((
            self.portable.run(code, grid, env, start, output)?,
            Route::Portable,
        ))
    }
}
