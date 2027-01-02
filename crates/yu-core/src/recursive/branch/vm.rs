//! Dispatch through dense indices. Depth is restored on return so that
//! sibling calls receive independent budgets, as in UnionFlow.drive.
use super::{
    Executable, Instruction as I, Program, Value,
    image::{BodyRef, SWITCH},
};
use crate::{effect, effect::nominal::Key, fatal::Exit};

#[derive(Debug, PartialEq, Eq)]
pub enum Outcome {
    Value(Value),
    Tagged {
        key: Key,
        name: String,
        payload: Option<Value>,
    },
    Timeout,
}

// Common tags stay inline. An entire immutable list occupies one slot,
// including when it crosses a handler return or a saved stack window.
#[derive(Clone)]
enum Slot {
    Atom(Atom),
    #[cfg(feature = "syntax")]
    List(lists::List),
    #[cfg(feature = "syntax")]
    Closure(std::rc::Rc<handlers::Closure>),
    #[cfg(feature = "syntax")]
    Answer(std::rc::Rc<handlers::Capture>),
    #[cfg(feature = "syntax")]
    Queue(handlers::Queue),
}
#[derive(Clone)]
struct Atom {
    tag: Option<LiveTag>,
    value: Value,
}

// Use one word for the two common indices on 64-bit targets. A
// word-sized discriminant also lets the enclosing Slot distinguish
// ordinary scalars without inspecting the value's own discriminant.
// A large owner or tag keeps its original full-width key.
#[derive(Clone, Debug, PartialEq, Eq)]
#[repr(usize)]
enum LiveTag {
    Inline { owner: u32, tag: u32 },
    Wide(std::rc::Rc<Key>),
}

impl LiveTag {
    fn new(key: Key) -> Self {
        match (u32::try_from(key.owner), u32::try_from(key.tag)) {
            (Ok(owner), Ok(tag)) => Self::Inline { owner, tag },
            _ => Self::Wide(std::rc::Rc::new(key)),
        }
    }

    fn key(&self) -> Key {
        match self {
            Self::Inline { owner, tag } => Key {
                owner: *owner as usize,
                tag: *tag as usize,
            },
            Self::Wide(key) => **key,
        }
    }
}

// Reuse large digit buffers without inlining the allocation path
// into every scalar transfer.
#[cfg(feature = "syntax")]
#[inline(never)]
fn copy_integer(to: &mut num_bigint::BigInt, from: &num_bigint::BigInt) {
    to.clone_from(from);
}

impl Slot {
    fn scalar(value: Value) -> Self {
        Self::Atom(Atom { tag: None, value })
    }

    #[cfg(feature = "syntax")]
    #[inline]
    fn write_bit(&mut self, bit: bool) {
        if let Self::Atom(Atom {
            tag: None,
            value: Value::Bit(old),
        }) = self
        {
            *old = bit;
        } else {
            self.replace_scalar(&Value::Bit(bit));
        }
    }

    #[cfg(feature = "syntax")]
    #[inline]
    fn copy_scalar(&mut self, value: &Value) {
        // The old scalar can stay in place only if it carries no tag.
        // Use the raw floating bits and preserve the source text allocation.
        let Self::Atom(Atom {
            tag: None,
            value: old,
        }) = self
        else {
            return self.replace_scalar(value);
        };
        match (old, value) {
            (Value::Num(x), Value::Num(y)) => copy_integer(x, y),
            (Value::Bit(x), Value::Bit(y)) => *x = *y,
            (Value::Float(x), Value::Float(y)) => *x = *y,
            (Value::Text(x), Value::Text(y)) => {
                if !std::sync::Arc::ptr_eq(x, y) {
                    x.clone_from(y);
                }
            }
            _ => self.replace_scalar(value),
        }
    }

    #[cfg(feature = "syntax")]
    #[inline(never)]
    fn replace_scalar(&mut self, value: &Value) {
        *self = Self::scalar(value.clone());
    }

    fn atom(&self) -> Option<&Atom> {
        match self {
            Self::Atom(v) => Some(v),
            #[cfg(feature = "syntax")]
            Self::List(_) | Self::Closure(_) | Self::Answer(_) | Self::Queue(_) => None,
        }
    }

    fn atom_mut(&mut self) -> Option<&mut Atom> {
        match self {
            Self::Atom(v) => Some(v),
            #[cfg(feature = "syntax")]
            Self::List(_) | Self::Closure(_) | Self::Answer(_) | Self::Queue(_) => None,
        }
    }

    fn take(self) -> Option<Atom> {
        match self {
            Self::Atom(v) => Some(v),
            #[cfg(feature = "syntax")]
            Self::List(_) | Self::Closure(_) | Self::Answer(_) | Self::Queue(_) => None,
        }
    }
}

impl Program {
    pub fn run(&self, entry: usize, v: Value, depth: usize) -> Option<Exit<Outcome>> {
        self.absolute().run(entry, v, depth)
    }
}

struct Frame<'a> {
    code: &'a [I],
    active: &'a super::Entry,
    pc: usize,
    base: usize,
    depth: usize,
}

// Only forward, unconditional jumps can separate a tail call from its
// return in a checked image. Nested true branches can have several.
fn returns(code: &[I], mut pc: usize) -> bool {
    while let I::Jump(next) = code[pc] {
        pc = next;
    }
    matches!(code[pc], I::Return)
}

/// The register prefix and the call stack survive across scalar evaluations.
/// `eval` restores both heights on success, including in a loop body.
#[derive(Default)]
struct Machine<'a> {
    stack: Vec<Slot>,
    frames: Vec<Frame<'a>>,
    #[cfg(feature = "syntax")]
    calls: Option<word::Machine<'a>>,
    #[cfg(feature = "syntax")]
    text_scratch: String,
}

impl Executable {
    pub fn run(&self, entry: usize, v: Value, depth: usize) -> Option<Exit<Outcome>> {
        self.observe(entry, v, depth, |_, _, _| Some(()))
    }

    // Returns.Cells.compiled_observe. A module publishes only completed
    // initializers, once each and in order. Plain calls erase the observer.
    fn observe(
        &self,
        entry: usize,
        v: Value,
        depth: usize,
        mut emit: impl FnMut(usize, Option<Key>, &Value) -> Option<()>,
    ) -> Option<Exit<Outcome>> {
        let first = self.0.public();
        self.0.public_body(entry)?.entries[v.kind() as usize].as_ref()?;
        if depth == 0 {
            return Some(Exit::Return(Outcome::Timeout));
        }
        let mut machine = Machine::default();
        machine.stack.reserve(self.0.initializers + 1);
        for slot in 0..self.0.initializers {
            match machine.eval(self, first + slot, Value::Bit(false), depth)? {
                Exit::Return(Some(value)) => {
                    let atom = value.atom()?;
                    emit(slot, atom.tag.as_ref().map(LiveTag::key), &atom.value)?;
                    machine.stack.push(value);
                }
                Exit::Return(None) => return Some(Exit::Return(Outcome::Timeout)),
                Exit::Abort(msg) => return Some(Exit::Abort(msg)),
            }
        }
        let value = match machine.eval(self, entry, v, depth)? {
            Exit::Return(Some(value)) => value,
            Exit::Return(None) => return Some(Exit::Return(Outcome::Timeout)),
            Exit::Abort(msg) => return Some(Exit::Abort(msg)),
        };
        let value = value.take()?;
        let result = if let Some(key) = value.tag.as_ref().map(LiveTag::key) {
            let layout = self.0.layout(key.owner)?;
            let (variant, port) = layout.variants.get(key.tag)?;
            Outcome::Tagged {
                key,
                name: format!("{}::{variant}", layout.name),
                payload: (*port != 0).then_some(value.value),
            }
        } else {
            Outcome::Value(value.value)
        };
        Some(Exit::Return(result))
    }
}

#[cfg(feature = "syntax")]
mod choices;
#[cfg(feature = "syntax")]
pub(crate) mod deferred;
#[cfg(feature = "syntax")]
mod select;
#[cfg(feature = "syntax")]
mod sum;
#[cfg(feature = "syntax")]
mod tape;
#[cfg(feature = "syntax")]
pub(crate) use tape::Tape;
#[cfg(feature = "syntax")]
mod text;
#[cfg(feature = "syntax")]
mod word;
#[cfg(feature = "syntax")]
pub(crate) use word::{CallPlan, WordPlan};
#[cfg(feature = "syntax")]
pub(crate) mod handlers;
#[cfg(feature = "syntax")]
pub(crate) mod lists;
#[cfg(feature = "syntax")]
pub(crate) mod primitive;

#[cfg(feature = "syntax")]
#[derive(Default)]
pub(crate) struct Memo {
    pub(crate) primitives: primitive::Memo,
    pub(crate) lists: lists::Memo,
}

#[cfg(feature = "syntax")]
#[derive(Clone)]
#[cfg_attr(
    all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) enum Step {
    Defer(Box<deferred::Body>),
    Query {
        query: crate::typeset::deferred::Query,
        input: Option<usize>,
        out: usize,
    },
    Handler(Box<handlers::Op>),
    List(Box<lists::Instruction>),
    Primitive(Box<primitive::Call>),
    Match {
        input: usize,
        result: usize,
        rule: std::sync::Arc<super::recognizer::Rule>,
        mode: super::recognizer::Mode,
    },
    Eval(usize),
    // Prepared only after validating the original steps.
    Select(
        #[cfg_attr(
            all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
            serde(with = "crate::recursive::branch::vm::print_skip")
        )]
        Box<select::Selection>,
    ),
    Assign(
        #[cfg_attr(
            all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
            serde(with = "crate::recursive::branch::vm::print_skip")
        )]
        select::Assignment,
    ),
    Binary(
        #[cfg_attr(
            all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
            serde(with = "crate::recursive::branch::vm::print_skip")
        )]
        select::Binary,
    ),
    Sum(
        #[cfg_attr(
            all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
            serde(with = "crate::recursive::branch::vm::print_skip")
        )]
        Box<sum::Sum>,
    ),
    // Adjacent initializers of a render chunk or a closed scalar call.
    // No intermediate cell is a control target.
    EvalRange {
        start: usize,
        end: usize,
    },
    Set {
        to: usize,
        from: usize,
    },
    Unless {
        test: usize,
        target: usize,
    },
    Jump(usize),
    // Dense, zero-based case labels. As with Jump, entries are absolute PCs.
    Switch {
        index: usize,
        targets: Box<[usize]>,
    },
    Offer {
        answer: usize,
        stop: bool,
        end: usize,
    },
    Resolve {
        start: usize,
        first: usize,
        value: usize,
    },
}

#[cfg(feature = "syntax")]
impl super::compile::Solved {
    pub(crate) fn check_steps(
        &self,
        steps: &mut [Step],
        kind: impl Fn(usize) -> handlers::Kind,
    ) -> bool {
        Program::validate_steps(None, self.initializers(), self.solved_types(), steps, kind)
    }
}

#[cfg(feature = "syntax")]
impl Program {
    #[cfg(test)]
    pub(crate) fn initializer_count(&self) -> usize {
        self.image().initializers
    }

    /// The scalar solution is shared with source representation decisions.
    pub(crate) fn solved_types(&self) -> impl Fn(usize) -> Option<super::Union> + '_ {
        // Step validation reads masks. Only the export API needs
        // absolute instruction operands for a relocated script.
        let image = &self.executable.0;
        let cursor = std::cell::Cell::new(0);
        move |slot: usize| {
            let i = image.public().checked_add(slot)?;
            let entry = match &self.relocation {
                Some(map) => {
                    map.lookup(i, &cursor)?.0.entries[super::Base::Bool as usize].as_ref()?
                }
                None => image.entry(i, super::Base::Bool)?,
            };
            entry.nominal.is_none().then_some(entry.returns)
        }
    }

    /// Validate the original control tape with the declarations from this
    /// image only. No type information is retained across edits or relinking.
    #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
    pub(crate) fn from_print_image(
        input: &[u8],
        count: usize,
        steps: &mut [Step],
        kind: impl Fn(usize) -> handlers::Kind,
    ) -> Option<Self> {
        let image = super::Image::load_print(input, count)?;
        let (executable, types) = image.link_with_types().ok()?;
        let program = Self {
            executable,
            relocation: None,
            signatures: Vec::new(),
        };
        let valid = match types {
            Some(types) => Self::validate_steps(
                Some(&program),
                count,
                |i| types.get(i).copied(),
                steps,
                kind,
            ),
            None => program.check_steps(steps, kind),
        };
        valid.then_some(program)
    }

    /// Transfers are outside the scalar graph. Check the representation
    /// masks after inference, including the edges of unexecuted branches,
    /// and mark continuations that can run without their arm registers.
    pub(crate) fn check_steps(
        &self,
        steps: &mut [Step],
        kind: impl Fn(usize) -> handlers::Kind,
    ) -> bool {
        Self::validate_steps(
            Some(self),
            self.executable.0.initializers,
            self.solved_types(),
            steps,
            kind,
        )
    }

    fn validate_steps(
        program: Option<&Self>,
        initializers: usize,
        mask: impl Fn(usize) -> Option<super::Union>,
        steps: &mut [Step],
        kind: impl Fn(usize) -> handlers::Kind,
    ) -> bool {
        #[cfg(test)]
        Self::trace_steps(steps);
        let relocation = program.and_then(|p| p.relocation.as_ref());
        let list = |i| kind(i) == handlers::Kind::List;
        let bit = |i| {
            kind(i) == handlers::Kind::Scalar
                && mask(i).is_some_and(|m| m.subset(super::Union::atom(super::Base::Bool)))
        };
        let mut candidates = handlers::Candidates::default();
        (0..steps.len()).all(|pc| match steps[pc] {
            Step::Defer(_) => program.is_some_and(|p| p.prepare_deferred(steps, pc, &mask, &kind)),
            Step::Query { query, input, out } => deferred::valid(query, input, out, &mask),
            Step::Handler(ref op) => {
                if relocation.is_some() || !op.valid(pc, steps, &mask, &kind) {
                    return false;
                }
                if let Some(program) = program {
                    if let handlers::Op::Resume {
                        after: Some(block), ..
                    } = op.as_ref()
                    {
                        block.prepare(pc, steps, &program.executable.0);
                    }
                    if let Step::Handler(op) = &mut steps[pc] {
                        candidates.record(pc, op);
                    }
                }
                true
            }
            Step::List(ref mut op) => op.valid(&mask, &list),
            Step::Primitive(ref call) => call.valid(&mask, &kind),
            Step::Match {
                input,
                result,
                ref rule,
                mode,
            } => {
                let text = Some(super::Union::atom(super::Base::Str));
                let width = rule.width(mode);
                mask(input) == text
                    && mask(result) == Some(super::Union::atom(super::Base::Bool))
                    && (1..=width).all(|i| mask(result + i) == text)
                    && (mode == super::recognizer::Mode::Whole
                        || (mask(result + 1 + width) == Some(super::Union::atom(super::Base::Int))
                            && mask(result + 2 + width) == text))
            }
            Step::Select(_) | Step::Assign(_) | Step::Binary(_) | Step::Sum(_) => false,
            Step::Eval(i) => kind(i) == handlers::Kind::Scalar && mask(i).is_some(),
            Step::EvalRange { start, end } => {
                start < end
                    && match relocation {
                        Some(map) => {
                            end < map.pages.len()
                                && map.pages.appends(start + 1, end + 1)
                                && (start..end).all(|i| kind(i) == handlers::Kind::Scalar)
                        }
                        None => {
                            end <= initializers
                                && (start..end)
                                    .all(|i| kind(i) == handlers::Kind::Scalar && mask(i).is_some())
                        }
                    }
            }
            Step::Set { to, from } => {
                kind(from) == kind(to) && mask(from).zip(mask(to)).is_some_and(|(x, y)| x.subset(y))
            }
            Step::Unless { test, target } => target <= steps.len() && bit(test),
            Step::Jump(to) => to <= steps.len(),
            Step::Switch { index, ref targets } => {
                kind(index) == handlers::Kind::Scalar
                    && mask(index) == Some(super::Union::atom(super::Base::Int))
                    && !targets.is_empty()
                    && targets.iter().all(|&dst| dst <= steps.len())
            }
            Step::Offer { answer, end, .. } => {
                matches!(steps.get(end), Some(Step::Resolve { start,first,value })
                    if *start <= pc && pc < end && *first <= answer && answer < *value)
                    && mask(answer) == Some(super::Union::atom(super::Base::Bool))
            }
            Step::Resolve {
                start,
                first,
                value,
            } => start <= pc && first <= value && bit(value),
        })
    }

    /// Execute checked control including handlers, choices and list operations.
    /// Iterations reuse slots and never consume call depth.
    #[cfg(test)]
    pub(crate) fn run_script(
        &self,
        steps: &[Step],
        depth: usize,
        calls: Option<&CallPlan>,
        memo: Option<&mut Memo>,
        provider: impl FnMut(usize, handlers::RequestKind<'_>) -> Option<handlers::Response>,
        publish: impl FnMut(Option<usize>, &Value) -> Option<()>,
    ) -> Option<Exit<Outcome>> {
        self.run_session::<true>(
            &Tape::fixed(steps.to_vec()),
            |_| false,
            depth,
            calls,
            memo,
            deferred::Session::Collect(&mut Vec::new()),
            |_, _, _| {},
            provider,
            publish,
        )
    }

    /// Assign and Binary are prepared only for Event::Private. Script and
    /// deferred evaluation both accept such writes without observing them.
    /// A raw observer may reject even a private write before it is logged.
    pub(crate) fn run_session<const OBSERVE_PRIVATE: bool>(
        &self,
        tape: &Tape,
        private: impl Fn(usize) -> bool,
        depth: usize,
        calls: Option<&CallPlan>,
        mut memo: Option<&mut Memo>,
        mut session: deferred::Session<'_, '_>,
        report: impl FnOnce(&str, &std::sync::Arc<str>, std::ops::Range<usize>),
        mut provider: impl FnMut(usize, handlers::RequestKind<'_>) -> Option<handlers::Response>,
        mut publish: impl FnMut(Option<usize>, &Value) -> Option<()>,
    ) -> Option<Exit<Outcome>> {
        if let Some(cache) = memo.as_deref_mut() {
            cache.lists.columns.reused = 0;
        }
        if depth == 0 {
            return Some(Exit::Return(Outcome::Timeout));
        }
        let exe = &self.executable;
        let mut machine = Machine {
            calls: calls.map(|plan| plan.machine(&exe.0)),
            ..Machine::default()
        };
        let first = exe.0.public();
        let cursor = std::cell::Cell::new(0);
        let slots = self
            .relocation
            .as_ref()
            .map_or(exe.0.initializers, |map| map.pages.len() - first);
        // Scalar evaluation pushes temporaries above the register file.
        // Leave a little headroom so the first push needn't double it.
        machine.stack = session.registers(slots);
        let mut choices = choices::Choices::default();
        let mut handlers = handlers::Runtime::new(&mut provider);
        let mut walks = lists::Walks::default();
        let mut text_state = primitive::TextState::default();
        let mut view = tape.read();
        let (mut pc, mut steps) = session.start(&view, &mut machine.stack)?;
        let end = steps.len();
        let mut prepare = true;
        loop {
            let mut observe = |i, v: &Value| {
                if OBSERVE_PRIVATE {
                    publish(i, v)
                } else {
                    Some(())
                }
            };
            // Stay in a small dispatch loop across private initializers and
            // their guards. Use the session's exact PCs, including every
            // resumed entry, and leave the next instruction in hand.
            let step = loop {
                let Some(step) = steps.get(pc) else {
                    if pc != steps.len() || !handlers.empty() {
                        return None;
                    }
                    let Some(next) = handlers.resume_event(&mut machine.stack, &mut choices)?
                    else {
                        return Some(Exit::Return(Outcome::Value(
                            session.result(steps, machine.stack)?,
                        )));
                    };
                    pc = next;
                    continue;
                };
                pc += 1;
                let jump = match *step {
                    Step::Assign(ref assignment) => assignment
                        .execute(&exe.0, &mut machine.stack, &mut choices, &mut observe)?
                        .next_jump(steps, &mut pc),
                    Step::Binary(ref op) => {
                        let Some(result) = op.evaluate(&exe.0, &machine.stack) else {
                            // A miss has no effects. Let the ordinary evaluator
                            // handle this instruction with its tagged operands.
                            break step;
                        };
                        let v = match result {
                            Exit::Return(v) => v,
                            Exit::Abort(msg) => return Some(Exit::Abort(msg)),
                        };
                        let i = op.to as usize;
                        observe(Some(i), &v)?;
                        let out = choices.destination(&mut machine.stack, i)?;
                        if let Value::Bit(b) = v {
                            out.write_bit(b);
                            select::Stored::Bit(i, b).next_jump(steps, &mut pc)
                        } else {
                            *out = Slot::scalar(v);
                            None
                        }
                    }
                    Step::Unless { test, target } => {
                        let Value::Bit(b) = machine.stack.get(test)?.atom()?.value else {
                            return None;
                        };
                        (!b).then_some(target)
                    }
                    _ => break step,
                };
                if let Some(target) = jump {
                    handlers.jump(target, steps)?;
                    choices.jump(target);
                    pc = target;
                }
            };
            // A cold entry has not touched the machine. Retry the exact
            // same PC after grouping, keeping the deferred session's end.
            if prepare
                && (matches!(step, Step::Eval(_))
                    || matches!(step, Step::List(op) if matches!(op.op, lists::Op::Select { .. })))
                && tape.pending(pc - 1)
            {
                drop(view);
                pc -= 1;
                prepare = tape.prepare_block(self, pc, &private);
                view = tape.read();
                steps = &view[..end];
                continue;
            }
            match *step {
                Step::Assign(_) | Step::Unless { .. } => unreachable!(),
                Step::Defer(ref body) => {
                    let id = session.capture(pc, body, &machine.stack)?;
                    *choices.destination(&mut machine.stack, body.id)? =
                        Slot::scalar(Value::Num(id.into()));
                    pc = body.end;
                }
                Step::Query { query, input, out } => {
                    let value = session.ask(query, input, &machine.stack)?;
                    *choices.destination(&mut machine.stack, out)? = Slot::scalar(value);
                }
                Step::Handler(ref op) => {
                    pc = handlers.execute(
                        op,
                        pc,
                        steps,
                        &mut machine.stack,
                        &mut choices,
                        &mut publish,
                    )?;
                    if choices.calls() >= depth {
                        return Some(Exit::Return(Outcome::Timeout));
                    }
                }
                Step::Primitive(ref call) => {
                    if let Err(failure) = call.execute(
                        &mut machine.stack,
                        &mut choices,
                        memo.as_deref_mut().map(|m| &mut m.primitives),
                        &mut text_state,
                    )? {
                        if let Some((path, source, range)) = failure.resource {
                            report(&path, &source, range);
                        }
                        return Some(Exit::Abort(failure.message));
                    }
                }
                Step::List(ref first_op) => {
                    // Keep the original entry at every PC. Stop before a
                    // selection so a cold block can still prepare its batch.
                    let mut op = first_op;
                    loop {
                        if let (lists::Op::Alias(src), None) = (&op.op, op.cast) {
                            let Slot::List(xs) = machine.stack.get(*src)? else {
                                return None;
                            };
                            let value = Slot::List(xs.clone());
                            *choices.destination(&mut machine.stack, op.to)? = value;
                        } else if !op.read_into(&mut machine.stack, &mut choices, &mut walks)?
                            && !op.write_range(&mut machine.stack, &mut choices)
                        {
                            let slot = match op.execute(
                                &machine.stack,
                                &mut walks,
                                memo.as_deref_mut().map(|m| &mut m.lists),
                            )? {
                                Exit::Return(slot) => slot,
                                Exit::Abort(msg) => return Some(Exit::Abort(msg)),
                            };
                            *choices.destination(&mut machine.stack, op.to)? = slot;
                        }
                        let Some(Step::List(next)) = steps.get(pc) else {
                            break;
                        };
                        if matches!(next.op, lists::Op::Select { .. }) {
                            break;
                        }
                        op = next;
                        pc += 1;
                    }
                }
                Step::Match {
                    input,
                    result,
                    ref rule,
                    mode,
                } => {
                    let Value::Text(text) = machine.stack.get(input)?.atom()?.value.clone() else {
                        return None;
                    };
                    let found = rule.run(&text, mode);
                    if mode == super::recognizer::Mode::Prefix {
                        let pos = result + 1 + rule.width(mode);
                        *choices.destination(&mut machine.stack, pos)? =
                            Slot::scalar(Value::Num(found.advance.into()));
                        *choices.destination(&mut machine.stack, pos + 1)? =
                            Slot::scalar(Value::Text(found.expected.unwrap_or_default()));
                    }
                    *choices.destination(&mut machine.stack, result)? =
                        Slot::scalar(Value::Bit(found.fields.is_some()));
                    if let Some(fields) = found.fields {
                        for (i, s) in fields.into_iter().enumerate() {
                            *choices.destination(&mut machine.stack, result + 1 + i)? =
                                Slot::scalar(Value::Text(s.into()));
                        }
                    }
                }
                Step::Select(ref run) => {
                    pc += run.execute(&exe.0, &mut machine.stack, &mut choices)? - 1;
                }
                Step::Eval(_) | Step::Sum(_) | Step::Binary(_) | Step::EvalRange { .. } => {
                    let range = match *step {
                        Step::Eval(i) => i..i + 1,
                        Step::Binary(ref op) => {
                            let i = op.to as usize;
                            i..i + 1
                        }
                        Step::Sum(ref plan) => {
                            plan.advance(&mut machine.stack, &mut choices)?;
                            plan.test..plan.test + 1
                        }
                        Step::EvalRange { start, end } => start..end,
                        _ => unreachable!(),
                    };
                    for i in range {
                        let (body, bias) = match &self.relocation {
                            Some(map) => {
                                let (body, bias) = map.lookup(first + i, &cursor)?;
                                (body.view(), bias)
                            }
                            None => (exe.0.bodies.get(first + i)?, 0),
                        };
                        let x = if let Some(result) = machine.direct(body, bias) {
                            match result {
                                Exit::Return(value) => Slot::scalar(value),
                                Exit::Abort(msg) => return Some(Exit::Abort(msg)),
                            }
                        } else {
                            match machine.eval_at(
                                exe,
                                body,
                                Value::Bit(false),
                                depth - choices.calls(),
                                bias,
                            )? {
                                Exit::Return(Some(x)) if x.atom()?.tag.is_none() => x,
                                Exit::Return(Some(_)) => return None,
                                Exit::Return(None) => return Some(Exit::Return(Outcome::Timeout)),
                                Exit::Abort(msg) => return Some(Exit::Abort(msg)),
                            }
                        };
                        publish(Some(i), &x.atom()?.value)?;
                        *choices.destination(&mut machine.stack, i)? = x;
                    }
                }
                Step::Set { .. } => {
                    // Each transfer sees the preceding writes, including
                    // their snapshots. A resumed entry starts at its own PC.
                    pc -= 1;
                    while let Some(&Step::Set { to, from }) = steps.get(pc) {
                        let x = machine.stack.get(from)?;
                        let destination = exe.0.bodies.get(first + to)?.entries
                            [super::Base::Bool as usize]
                            .as_ref()?;
                        if let Some(a) = x.atom()
                            && !destination.returns.contains(a.value.kind())
                        {
                            return None;
                        }
                        choices.transfer(&mut machine.stack, from, to)?;
                        pc += 1;
                    }
                }
                Step::Jump(to) => {
                    handlers.jump(to, steps)?;
                    choices.jump(to);
                    pc = to;
                }
                Step::Switch { index, ref targets } => {
                    let Value::Num(i) = &machine.stack.get(index)?.atom()?.value else {
                        return None;
                    };
                    let to = *targets.get(usize::try_from(i).ok()?)?;
                    handlers.jump(to, steps)?;
                    choices.jump(to);
                    pc = to;
                }
                Step::Offer { answer, stop, end } => {
                    let Step::Resolve { start, first, .. } = steps[end] else {
                        return None;
                    };
                    let inside = handlers.alternative(start..end)?;
                    choices.offer(start..end, first, answer, stop, pc, inside);
                }
                Step::Resolve { value, .. } => {
                    let Value::Bit(b) = machine.stack.get(value)?.atom()?.value else {
                        return None;
                    };
                    if let Some((next, inside)) = choices.resolve(pc - 1, b, &mut machine.stack) {
                        handlers.resume_alternative(&inside);
                        pc = next;
                    }
                }
            }
        }
    }
}

impl<'a> Machine<'a> {
    fn eval(
        &mut self,
        exe: &'a Executable,
        index: usize,
        v: Value,
        depth: usize,
    ) -> Option<Exit<Option<Slot>>> {
        self.eval_at(exe, exe.0.bodies.get(index)?, v, depth, 0)
    }

    #[cfg(feature = "syntax")]
    fn direct<'s>(&'s mut self, body: BodyRef<'s>, bias: isize) -> Option<Exit<Value>> {
        use super::Op;
        use num_traits::One;

        // Straight scalar initializers never read their dummy argument.
        // Each pattern below ends at Return and leaves the operand stack
        // unchanged. A miss has no side effects, including on a dead arm.
        body.entries[super::Base::Bool as usize].as_ref()?;
        let stack = &self.stack;
        let read = |op: &'s I| match op {
            I::Push(v) => Some(v),
            I::Capture(i) => {
                let cell = stack.get(i.checked_add_signed(bias)?)?.atom()?;
                cell.tag.is_none().then_some(&cell.value)
            }
            _ => None,
        };
        let value = match body.code {
            [x, I::Return] => read(x)?,
            [cond, I::JumpUnless(4), yes, I::Jump(5), no, I::Return] => {
                let Value::Bit(test) = read(cond)? else {
                    return None;
                };
                read(if *test { yes } else { no })?
            }
            [x, I::Display, I::Return] => match read(x)? {
                text @ Value::Text(_) => text,
                value => return Some(Exit::Return(value.display_text())),
            },
            [x, I::Format(spec), I::Return] => return Some(Exit::Return(spec.render(read(x)?)?)),
            [x, I::Cast(to), I::Return] => {
                return Some(Exit::Return(read(x)?.clone().convert(*to)?));
            }
            [a, b, I::Op(Op::Append), I::Return] => {
                return text::append(&mut self.text_scratch, read(a)?, read(b)?).map(Exit::Return);
            }
            [a, b, I::Op(op), I::Return] => {
                return op.borrowed(read(a)?, read(b)?);
            }
            // Half-open ranges use an inclusive cursor test. Over exact
            // integers, i > end - 1 iff i >= end, including negative ends.
            [
                a,
                b,
                I::Push(Value::Num(one)),
                I::Op(Op::Sub),
                I::Op(Op::Greater),
                I::Return,
            ] if one.is_one() => {
                let (Value::Num(i), Value::Num(end)) = (read(a)?, read(b)?) else {
                    return None;
                };
                return Some(Exit::Return(Value::Bit(i >= end)));
            }
            [code @ .., I::Return] if matches!(code.last(), Some(I::Op(Op::Append))) => {
                return text::join(&mut self.text_scratch, code, read).map(Exit::Return);
            }
            _ => return None,
        };
        Some(Exit::Return(value.clone()))
    }

    // Nonzero bias is confined to straight initializers with no calls.
    fn eval_at(
        &mut self,
        exe: &'a Executable,
        body: BodyRef<'a>,
        v: Value,
        mut depth: usize,
        bias: isize,
    ) -> Option<Exit<Option<Slot>>> {
        let Self { stack, frames, .. } = self;
        let mut code = body.code;
        let mut active = body.entries[v.kind() as usize].as_ref()?;
        let (mut pc, mut base) = (0, stack.len());
        stack.push(Slot::scalar(v));
        loop {
            let instr = &code[pc];
            pc += 1;
            match instr {
                I::Push(v) => stack.push(Slot::scalar(v.clone())),
                I::Action(action) => match action.code.run(action.fuel) {
                    effect::Outcome::Returned(effect::Value::Int(i)) => {
                        stack.push(Slot::scalar(Value::Num(i.into())))
                    }
                    effect::Outcome::Returned(effect::Value::Bit(b)) => {
                        stack.push(Slot::scalar(Value::Bit(b)))
                    }
                    effect::Outcome::Timeout => return Some(Exit::Return(None)),
                    _ => return None,
                },
                I::Load(i) => stack.push(stack[base + i].clone()),
                I::Capture(i) => stack.push(stack[i.checked_add_signed(bias)?].clone()),
                I::Make { owner, tag } => {
                    stack.last_mut()?.atom_mut()?.tag = Some(LiveTag::new(Key {
                        owner: *owner,
                        tag: *tag,
                    }));
                }
                I::Invoke(start) | I::Dispatch { start, .. } => {
                    let slot = if let I::Dispatch { owner, count, .. } = instr {
                        let key = stack.last_mut()?.atom_mut()?.tag.take()?.key();
                        if key.owner != *owner || key.tag >= *count {
                            return None;
                        }
                        start + key.tag
                    } else {
                        *start
                    };
                    if depth == 1 {
                        return Some(Exit::Return(None));
                    }
                    let address = active.calls[slot];
                    #[cfg(feature = "syntax")]
                    if let Some(vm) = &mut self.calls
                        && vm.accepts(address)
                    {
                        let arg = stack.pop()?.take()?;
                        if arg.tag.is_some() {
                            return None;
                        }
                        match vm.call(address, arg.value, depth - 1)? {
                            Exit::Return(Some(value)) => stack.push(Slot::scalar(value)),
                            Exit::Return(None) => return Some(Exit::Return(None)),
                            Exit::Abort(msg) => return Some(Exit::Abort(msg)),
                        }
                        continue;
                    }
                    if returns(code, pc) {
                        // Frame.enter: retain the argument and the caller's
                        // prefix. No other local is live across the jump.
                        let arg = stack.pop()?;
                        stack.truncate(base);
                        stack.push(arg);
                    } else {
                        frames.push(Frame {
                            code,
                            active,
                            pc,
                            base,
                            depth,
                        });
                        base = stack.len() - 1;
                    }
                    let body = exe.0.bodies.at(address / super::STRIDE);
                    code = body.code;
                    let tag = match address % super::STRIDE {
                        SWITCH => stack[base].atom()?.value.kind() as usize,
                        direct => direct,
                    };
                    active = body.entries[tag].as_ref()?;
                    pc = 0;
                    depth -= 1;
                }
                I::Return => {
                    let value = stack.pop()?;
                    stack.truncate(base);
                    let Some(frame) = frames.pop() else {
                        return Some(Exit::Return(Some(value)));
                    };
                    stack.push(value);
                    // A tail chain can consume many logical levels while
                    // there is only one physical return point to restore.
                    code = frame.code;
                    active = frame.active;
                    pc = frame.pc;
                    base = frame.base;
                    depth = frame.depth;
                }
                I::JumpUnless(dest) => {
                    let Value::Bit(condition) = stack.pop()?.take()?.value else {
                        return None;
                    };
                    if !condition {
                        pc = *dest;
                    }
                }
                I::Jump(dest) => pc = *dest,
                I::Format(spec) => {
                    let value = stack.pop()?.take()?.value;
                    stack.push(Slot::scalar(spec.render(&value)?));
                }
                I::Display => {
                    let value = stack.pop()?.take()?.value;
                    stack.push(Slot::scalar(match value {
                        Value::Text(_) => value,
                        _ => value.display_text(),
                    }));
                }
                I::Index(span) | I::CapturedIndex(span) => {
                    let Value::Num(i) = stack.pop()?.take()?.value else {
                        return None;
                    };
                    let elements = if matches!(instr, I::CapturedIndex(_)) {
                        span.slots(&stack[..base])?
                    } else {
                        span.slots(stack.get(base..)?)?
                    };
                    match crate::fatal::index(elements, &i) {
                        Exit::Return(slot) => stack.push(slot.clone()),
                        Exit::Abort(message) => return Some(Exit::Abort(message)),
                    }
                }
                I::Stop => {
                    let Value::Text(message) = stack.pop()?.take()?.value else {
                        return None;
                    };
                    return Some(Exit::Abort(message));
                }
                I::Cast(to) => {
                    let value = stack.pop()?.take()?.value.convert(*to)?;
                    stack.push(Slot::scalar(value));
                }
                I::Op(op) => {
                    let right = stack.pop()?.take()?.value;
                    let left = stack.pop()?.take()?.value;
                    match op.apply(left, right)? {
                        Exit::Return(value) => stack.push(Slot::scalar(value)),
                        Exit::Abort(message) => return Some(Exit::Abort(message)),
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests;

// A skipped enum variant can renumber following variants in binary
// formats. Keep its position but refuse to cache its payload.
#[cfg(all(feature = "syntax", feature = "pdf", not(target_family = "wasm")))]
mod print_skip {
    use serde::{Deserializer, Serializer, de, ser};

    pub(super) fn serialize<T, S: Serializer>(_: &T, _: S) -> Result<S::Ok, S::Error> {
        Err(ser::Error::custom("unsupported print instruction"))
    }

    pub(super) fn deserialize<'a, T, D: Deserializer<'a>>(_: D) -> Result<T, D::Error> {
        Err(de::Error::custom("unsupported print instruction"))
    }
}
