//! A deferred region is skipped on the document path. On a later call
//! the only live-ins are frozen values and the compositor's read port.
use super::{I, Program, Slot, Step, Value, handlers::Kind};
use crate::{
    interval::Base,
    recursive::branch::Union,
    typeset::deferred::{Answer, Ask, Query},
};
use std::cell::RefCell;

#[derive(Clone)]
#[cfg_attr(
    all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) struct Body {
    pub id: usize,
    pub end: usize,
    pub result: usize,
    pub limit: usize,
    pub inputs: Box<[usize]>,
}

pub(crate) struct Capture {
    pc: usize,
    values: Box<[Slot]>,
}

// A single scratch register file per run. Only the captured inputs and
// the body's private interval need clearing between successful calls.
#[derive(Default)]
pub(crate) struct Scratch(std::cell::Cell<Vec<Slot>>);

pub(crate) enum Session<'a, 'q> {
    Collect(&'a mut Vec<Capture>),
    Evaluate {
        capture: &'a Capture,
        ask: &'a mut Ask<'q>,
        error: &'a mut Option<String>,
        scratch: &'a Scratch,
    },
}

impl Session<'_, '_> {
    pub(super) fn registers(&self, count: usize) -> Vec<Slot> {
        let mut stack = match self {
            Self::Collect(_) => Vec::new(),
            Self::Evaluate { scratch, .. } => scratch.0.take(),
        };
        if stack.len() != count {
            stack.reserve(count + count.min(16));
            stack.resize_with(count, || Slot::scalar(Value::Bit(false)));
        }
        stack
    }

    pub(super) fn start<'s>(
        &self,
        steps: &'s [Step],
        stack: &mut [Slot],
    ) -> Option<(usize, &'s [Step])> {
        let Self::Evaluate { capture, .. } = self else {
            return Some((0, steps));
        };
        let Step::Defer(body) = steps.get(capture.pc - 1)? else {
            return None;
        };
        for (&i, value) in body.inputs.iter().zip(&capture.values) {
            *stack.get_mut(i)? = value.clone();
        }
        Some((capture.pc, steps.get(..body.end)?))
    }

    pub(super) fn result(&self, steps: &[Step], mut stack: Vec<Slot>) -> Option<Value> {
        let Self::Evaluate {
            capture, scratch, ..
        } = self
        else {
            return Some(Value::Bit(false));
        };
        let Step::Defer(body) = steps.get(capture.pc - 1)? else {
            return None;
        };
        let value = stack.get(body.result)?.atom()?.value.clone();
        for i in body.inputs.iter().copied().chain(body.id..body.limit) {
            *stack.get_mut(i)? = Slot::scalar(Value::Bit(false));
        }
        scratch.0.set(stack);
        Some(value)
    }

    pub(super) fn capture(&mut self, pc: usize, body: &Body, stack: &[Slot]) -> Option<usize> {
        let Self::Collect(boxes) = self else {
            return None;
        };
        let id = boxes.len();
        let values = body
            .inputs
            .iter()
            .map(|&i| stack.get(i).cloned())
            .collect::<Option<_>>()?;
        boxes.push(Capture { pc, values });
        Some(id)
    }

    pub(super) fn ask(
        &mut self,
        query: Query,
        input: Option<usize>,
        stack: &[Slot],
    ) -> Option<Value> {
        let Self::Evaluate { ask, error, .. } = self else {
            return None;
        };
        let arg = match input {
            Some(i) => {
                let Value::Text(text) = &stack.get(i)?.atom()?.value else {
                    return None;
                };
                text.as_ref()
            }
            None => "",
        };
        match ask(query, arg) {
            Ok(Answer::Number(n)) if query != Query::Reference => Some(Value::Num(n.into())),
            Ok(Answer::Text(text)) if query == Query::Reference => Some(Value::Text(text.into())),
            Err(e) => {
                **error = Some(e);
                None
            }
            _ => None,
        }
    }
}

pub(super) fn valid(
    query: Query,
    input: Option<usize>,
    out: usize,
    mask: &impl Fn(usize) -> Option<Union>,
) -> bool {
    let unit = matches!(query, Query::Pages | Query::Here);
    let result = if query == Query::Reference {
        Base::Str
    } else {
        Base::Int
    };
    mask(out) == Some(Union::atom(result))
        && match input {
            None => unit,
            Some(i) => !unit && mask(i) == Some(Union::atom(Base::Str)),
        }
}

impl Program {
    // Inspect the checked code before selection batching. Reuse the list
    // validator's operand walk to include column, index and range inputs.
    pub(super) fn prepare_deferred(
        &self,
        steps: &mut [Step],
        pc: usize,
        mask: &impl Fn(usize) -> Option<Union>,
        kind: &impl Fn(usize) -> Kind,
    ) -> bool {
        let (prefix, tail) = steps.split_at_mut(pc + 1);
        let Step::Defer(body) = &prefix[pc] else {
            return false;
        };
        let Some(region) = tail
            .get_mut(..body.end.saturating_sub(pc + 1))
            .filter(|_| body.end > pc)
        else {
            return false;
        };
        // Driver::defer_text ends the body with this jump. Check the
        // fence on restore too, before any full-tape batch can straddle
        // the end of the shorter evaluation session.
        if !matches!(region.last(), Some(Step::Jump(end)) if *end == body.end)
            || self.relocation.is_some()
            || mask(body.id) != Some(Union::atom(Base::Int))
            || mask(body.result) != Some(Union::atom(Base::Str))
        {
            return false;
        }
        let image = &self.executable.0;
        let inputs = RefCell::new(Vec::new());
        let read = |i| {
            if i < body.id {
                inputs.borrow_mut().push(i)
            }
        };
        let captures = |code: &[I]| {
            for op in code {
                match op {
                    I::Capture(i) => read(*i),
                    I::CapturedIndex(span) => (span.start..span.start + span.count).for_each(read),
                    _ => (),
                }
            }
        };
        // Follow only the scalar helpers reachable from this region.
        // As in Image::ordered, inspect all specializations of each body.
        let calls = RefCell::new(Vec::new());
        let scan = |i: usize| {
            let Some(b) = image.bodies.get(i) else {
                return false;
            };
            captures(b.code);
            let mut todo = calls.borrow_mut();
            for entry in b.entries.stored().iter().flatten() {
                todo.extend(entry.calls.iter().map(|op| op / super::super::STRIDE));
            }
            true
        };
        let local = |i| i > body.id && i < body.limit;
        let eval = |i: usize| local(i) && scan(image.public() + i);
        read(body.result);
        let inside = |target| (pc + 1..=body.end).contains(&target);
        for step in region {
            let ok = match step {
                Step::Eval(i) => eval(*i),
                Step::EvalRange { start, end } => (*start..*end).all(eval),
                Step::Set { to, from } => {
                    read(*from);
                    local(*to)
                }
                Step::Jump(target) => inside(*target),
                Step::Switch { index, targets } => {
                    read(*index);
                    targets.iter().copied().all(inside)
                }
                Step::Unless { test, target } => {
                    read(*test);
                    inside(*target)
                }
                Step::Query { input, out, .. } => {
                    if let Some(i) = input {
                        read(*i)
                    }
                    local(*out)
                }
                Step::Match {
                    input,
                    result,
                    rule,
                    mode,
                } => {
                    read(*input);
                    let extra = if *mode == super::super::recognizer::Mode::Prefix {
                        2
                    } else {
                        0
                    };
                    local(*result) && *result + rule.width(*mode) + extra < body.limit
                }
                Step::Primitive(call) => {
                    call.args
                        .iter()
                        .take(call.op.signature().0.len())
                        .copied()
                        .for_each(read);
                    local(call.result) && call.result + call.op.signature().1.len() <= body.limit
                }
                Step::List(op) => {
                    local(op.to)
                        && op.valid(
                            &|i| {
                                read(i);
                                mask(i)
                            },
                            &|i| kind(i) == Kind::List,
                        )
                }
                _ => false,
            };
            if !ok {
                return false;
            }
        }
        let mut seen = rustc_hash::FxHashSet::default();
        loop {
            let Some(i) = calls.borrow_mut().pop() else {
                break;
            };
            if seen.insert(i) && !scan(i) {
                return false;
            }
        }
        let mut inputs = inputs.into_inner();
        inputs.sort_unstable();
        inputs.dedup();
        let Step::Defer(body) = &mut steps[pc] else {
            unreachable!()
        };
        body.inputs = inputs.into_boxed_slice();
        true
    }
}
