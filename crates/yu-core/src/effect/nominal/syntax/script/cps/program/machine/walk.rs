//! Resolve one recursive case analysis, including the actual callbacks,
//! into local values and explicit continuations. Only the branch chosen
//! at run time reads its payload. All references borrow the live VM.
//! No real register, mark or return is consumed until the final return or cut.
use super::*;
use direct::Word;

mod cache;
pub(in super::super) use cache::WalkCache;
mod lower;
#[cfg(all(feature = "jit", target_pointer_width = "64"))]
mod native;
#[cfg(all(feature = "jit", target_pointer_width = "64"))]
#[derive(Default)]
pub(super) struct Projections(std::cell::RefCell<Vec<native::Trace>>);
mod run;
#[cfg(test)]
mod tests;

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn walk(&mut self, id: u32, local: u32) -> Option<Run<()>> {
        let tree = local.checked_sub(1)? as usize;
        if self.calls.last()?.root != id || !nested(self.regs.get(self.base + local as usize)?) {
            return None;
        }
        let remaining = self.depth.checked_sub(self.used)?;
        let (plan, inputs, hit) = cache::resolve(self, id, tree)?;
        #[cfg(all(feature = "jit", target_pointer_width = "64"))]
        let done = {
            let mut counts = self.report.walk_native;
            let attempt = native::attempt(
                &plan,
                self.p,
                remaining,
                &inputs,
                tree,
                &self.projections,
                &mut counts,
            )
            .or_else(|| {
                let done = plan.run(self.p, remaining, inputs)?;
                counts.interpreted = counts.interpreted.saturating_add(done.steps);
                Some(done)
            });
            self.report.walk_native = counts;
            attempt
        };
        #[cfg(not(all(feature = "jit", target_pointer_width = "64")))]
        let done = plan.run(self.p, remaining, inputs);
        let Completed {
            exit,
            cells,
            requests,
            state,
            ..
        } = done?;
        #[cfg(test)]
        let cut = !matches!(exit, Exit::Return(_));
        let outcome = match exit {
            Exit::Return(value) => {
                if let Some(Handler::Resume { key, .. }) = plan.handler {
                    self.ssa_commit(key, requests, 0, Some(state))?;
                }
                self.publish_walk(cells);
                Some(self.returned(value))
            }
            Exit::Stop(answer) => {
                let Handler::Resume { key, .. } = plan.handler? else {
                    return None;
                };
                match self.ssa_stop(key, requests, 0, answer, |m| m.publish_walk(cells)) {
                    Ok(false) => None,
                    Ok(true) => Some(Ok(())),
                    Err(e) => Some(Err(e)),
                }
            }
            Exit::Abort(payload) => {
                // No handler has run since selection. This arm cannot
                // observe the suspended calls because it has no resumption.
                let Handler::Abort { key, .. } = plan.handler? else {
                    return None;
                };
                self.publish_walk(cells);
                Some(self.send(0, key, payload, 0))
            }
        }?;
        if !hit {
            self.p.walks.remember(&plan);
        }
        #[cfg(test)]
        {
            self.report.walk_hits += usize::from(hit);
            self.report.walk_sends += requests;
            self.report.walk_cuts += usize::from(cut);
        }
        Some(outcome)
    }

    fn publish_walk(&mut self, cells: Cells) {
        // No more fallible work. The positions are distinct outer cells;
        // unwinding the real frame cannot invalidate any of them.
        for (pos, word) in cells {
            self.regs[pos] = word.expand();
        }
        // The normal tail path can release a long chain one link at
        // a time. Borrowing the entire root must not turn that into
        // recursive Rust destruction when the real frame is popped.
        for arg in &mut self.regs[self.base + 1..] {
            if matches!(
                arg,
                V::Variant(_, false) | V::Tuple(_, false) | V::Node(_) | V::WideNode(_)
            ) {
                discard(std::mem::replace(arg, V::Unit));
            }
        }
    }
}

// Resolving a callback and both branches costs more than a terminal
// case or a single link. Look only one level into a plain payload.
// A tuple inside another tuple may still hide a recursive child.
fn nested(root: &V) -> bool {
    fn candidate(x: &V) -> bool {
        match x {
            V::Variant(pair, false) => matches!(
                pair.1,
                Some(V::Tuple(..) | V::Variant(..) | V::Node(_) | V::WideNode(_))
            ),
            V::Tuple(..) | V::Node(_) | V::WideNode(_) => true,
            _ => false,
        }
    }
    if let Some((_, fields)) = root.plain_fields() {
        fields.iter().take(16).any(candidate)
    } else {
        matches!(root, V::Variant(pair, false) if pair.1.as_ref().is_some_and(candidate))
    }
}

fn discard(root: V) {
    let mut pending = SmallVec::<[V; 8]>::new();
    pending.push(root);
    while let Some(value) = pending.pop() {
        match value {
            V::Variant(v, false) => {
                if let Ok((_, Some(payload))) = Rc::try_unwrap(v) {
                    pending.push(payload);
                }
            }
            V::Tuple(v, false) => {
                if let Ok(fields) = Rc::try_unwrap(v) {
                    pending.extend(fields);
                }
            }
            V::Node(v) => {
                if let Ok(node) = Rc::try_unwrap(v) {
                    pending.extend(node.fields);
                }
            }
            V::WideNode(v) => {
                if let Ok(node) = Rc::try_unwrap(v) {
                    pending.extend(node.fields);
                }
            }
            _ => (),
        }
    }
}

// A name denotes either a definition within this activation or an input
// fixed across the entire descent (including captures of the callback).
#[derive(Clone, Copy, PartialEq, Eq)]
struct Name(u16);
const FIXED: u16 = 1 << 15;
const ARGS: usize = 4;

#[derive(Clone, Copy)]
enum Step {
    Case(Name, u32, Option<u16>, usize),
    Unless(Name, usize),
    Unpack(Name, u16, u16),
    Item(Name, usize, u16),
    Length(Name, u16),
    RequireFloat(Name),
    ToFloat(Name, u16),
    Binary(Name, Arithmetic, Name, u16),
    Divide(Name, real::IntegerDivision, Name, u16),
    Not(Name, u16),
    Load(usize, u16),
    Store(usize, Name),
    Request(Name, u16),
    Resume {
        reply: Name,
        next: Name,
        dst: u16,
    },
    Stop(Name),
    Abort(Name),
    Jump(usize),
    // Absence of a destination means the callee inherits our return.
    Descend {
        args: [Name; ARGS],
        cost: usize,
        result: Option<u16>,
    },
    Return(Name),
    Reject,
}

// A compact constructor and its logical tuple share an owner. Only
// matching the constructor can produce a handle for its tuple.
#[derive(Clone, Copy)]
enum Handle<'a> {
    Value(&'a V),
    Fields(&'a V),
}

impl<'a> Handle<'a> {
    fn variant(self) -> Option<(&'a Tag, Option<Self>)> {
        match self {
            Self::Value(V::Variant(pair, false)) => {
                Some((&pair.0, pair.1.as_ref().map(Self::Value)))
            }
            Self::Value(v) => Some((v.node_parts()?.0, Some(Self::Fields(v)))),
            Self::Fields(_) => None,
        }
    }

    fn fields(self) -> Option<&'a [V]> {
        match self {
            Self::Value(V::Tuple(fields, false)) => Some(fields),
            Self::Fields(v) => Some(v.node_parts()?.1),
            _ => None,
        }
    }

    fn cell(self) -> Option<Cell<'a>> {
        match self {
            Self::Value(v) => Cell::input(v),
            Self::Fields(v) => Some(Cell::Fields(v)),
        }
    }
}

// Keep both borrowed alternatives pointer-sized in each portable
// register. The decoder's handle table never needs room for a Word.
#[derive(Clone, Copy)]
enum Cell<'a> {
    Data(&'a V),
    Fields(&'a V),
    Scalar(Word),
}

impl<'a> Cell<'a> {
    const EMPTY: Self = Self::Scalar(Word::Unit);

    fn input(v: &'a V) -> Option<Self> {
        if matches!(v, V::Unit) {
            Some(Self::EMPTY)
        } else if let Some(x) = Word::number(v) {
            Some(Self::Scalar(x))
        } else if !v.mobile() {
            Some(Self::Data(v))
        } else {
            None
        }
    }

    fn handle(self) -> Option<Handle<'a>> {
        match self {
            Self::Data(v) => Some(Handle::Value(v)),
            Self::Fields(v) => Some(Handle::Fields(v)),
            Self::Scalar(_) => None,
        }
    }

    fn number(self) -> Option<Word> {
        match self {
            Self::Scalar(x) => Some(x),
            _ => None,
        }
    }
}

type Cells = SmallVec<[(usize, Word); 2]>;

// Code and guards only. No run's roots, cells, reply counts or active
// permissions can be retained by the immutable program.
struct Template {
    id: u32,
    code: Vec<Step>,
    width: usize,
    bindings: Vec<cache::Binding>,
    references: Vec<u16>,
    handler: Option<Handler>,
    grants: Vec<usize>,
    #[cfg(all(feature = "jit", target_pointer_width = "64"))]
    heat: native::Heat,
}

#[derive(Clone, Copy)]
enum Handler {
    Resume { key: usize, table: usize },
    Abort { key: usize, table: usize },
}

impl Handler {
    fn key(self) -> usize {
        match self {
            Self::Resume { key, .. } | Self::Abort { key, .. } => key,
        }
    }
}

struct Inputs<'a> {
    cells: Cells,
    aliases: SmallVec<[usize; 2]>,
    state: i64,
    fixed: SmallVec<[Cell<'a>; 8]>,
    initial: [Cell<'a>; ARGS],
}

struct Completed {
    #[cfg(all(feature = "jit", target_pointer_width = "64"))]
    steps: usize,
    exit: Exit,
    cells: Cells,
    requests: usize,
    state: i64,
}

enum Exit {
    Return(V),
    Stop(V),
    Abort(V),
}
