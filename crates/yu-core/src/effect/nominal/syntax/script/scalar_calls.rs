//! Reuse the scalar initializer code of a closed call in this one script.
//! Only local control edges are replayed. Eval still executes the same
//! bytecode on every call and does not push a VM call or handler frame.
use super::{
    bindings::{Definition, Param},
    *,
};

mod inputs;
use inputs::Inputs;

#[derive(Default)]
pub(super) struct Cache {
    // Preserve the unary scalar specializations. For a group keep one
    // checked layout per body and numeric mode. A mismatch falls back
    // without accumulating entries for arbitrary caller record shapes.
    bodies: rustc_hash::FxHashMap<(Node, Option<Base>, bool), Option<Rc<Body>>>,
}

pub(super) enum Action {
    Compile(Option<Start>),
    Reuse(Data),
}

pub(super) struct Start {
    inputs: Inputs,
    first_body: usize,
    input: usize,
    pc: usize,
    ties: usize,
    numeric: Option<Rc<rows::arithmetic::Selection>>,
}

struct Body {
    inputs: Inputs,
    depth: usize,
    input: usize,
    control: Box<[Step]>,
    numeric: Option<Rc<rows::arithmetic::Selection>>,
    result: usize,
    output: Base,
}

impl Driver<'_> {
    pub(super) fn scalar_call(&mut self, f: &Definition, local: &mut Env) -> Action {
        let ordinary = Action::Compile(None);
        if !f.module_binding
            || f.params.is_empty()
            || f.receiver.is_some()
            || f.recursive.get()
            || self.effects.in_box
            || local.names.len() != f.params.len()
            || local.role_slots.is_some()
            || local.slot_stamp.is_some()
            || local.representations.is_some()
            || local.peers.is_some()
            || !f
                .inferred
                .get()
                .is_some_and(|s| s.pure_scalar_call(f.params.len()))
            || !f.params.iter().all(
                |p| matches!(p, Param::Pattern { node, .. } if self.parameters.contains_key(node)),
            )
        {
            return ordinary;
        }
        let single = if f.params.len() == 1 {
            match local.names.values().next() {
                Some(Data::Scalar(base, Expr::Read(_))) => Some(*base),
                Some(Data::Record(..)) => None,
                _ => return ordinary,
            }
        } else {
            None
        };
        let key = (f.body.clone(), single, local.numeric.is_some());
        if let Some(cached) = self.scalar_calls.bodies.get(&key) {
            let Some(b) = cached else {
                return ordinary;
            };
            if b.numeric != local.numeric {
                return ordinary;
            }
            // A deeper expansion has to pass with_call's limit itself.
            if self.depth <= b.depth {
                let Some(sources) = b.inputs.sources(local) else {
                    return ordinary;
                };
                let b = Rc::clone(b);
                return Action::Reuse(b.emit(self, &sources));
            }
        }

        let Some(inputs) = Inputs::new(local, single) else {
            return ordinary;
        };
        let input = self.cells.len();
        inputs.bind(self, local);
        Action::Compile(Some(Start {
            inputs,
            first_body: self.cells.len(),
            input,
            pc: self.steps.len(),
            ties: self.weak.ties.len(),
            numeric: local.numeric.clone(),
        }))
    }
}

impl Start {
    pub(super) fn finish(self, d: &mut Driver<'_>, f: &Definition, result: Data) -> Data {
        let key = (f.body.clone(), self.inputs.single(), self.numeric.is_some());
        let body = self.closed(d, &result);
        let value = match &body {
            Some(b) => b.copy_out(d),
            None => result,
        };
        d.scalar_calls.bodies.insert(key, body.map(Rc::new));
        value
    }

    fn closed(self, d: &Driver<'_>, value: &Data) -> Option<Body> {
        let Data::Scalar(output, Expr::Read(slot)) = value else {
            return None;
        };
        let end = d.steps.len();
        let mut next = self.first_body;
        // Require at least four steps and more work than the input
        // and result transfers. Reads are one-based, Eval slots zero-based.
        let transfers = self.first_body - self.input + 1;
        if end - self.pc < 4
            || end - self.pc <= transfers
            || self.ties != d.weak.ties.len()
            || *slot <= self.input
        {
            return None;
        }
        let mut cells = d.cells.tail(next)?.iter().zip(&d.publish[next..]);
        for (pc, step) in d.steps.iter().enumerate().skip(self.pc) {
            let forward = |target| pc < target && target <= end;
            match step {
                Step::Eval(i)
                    if *i == next
                        && let (expr, Event::Private) = cells.next()?
                        && closed_expr(expr, self.input, next) =>
                {
                    next += 1
                }
                Step::Primitive(call) if call.result == next && !call.op.list_result() => {
                    let (args, results) = call.op.signature();
                    for (k, &arg) in call.args[..args.len()].iter().enumerate() {
                        if call.op.list_input(k) || !(self.input..next).contains(&arg) {
                            return None;
                        }
                    }
                    // transfer_cell reserves a private literal for each output.
                    for _ in results {
                        if !matches!(cells.next()?, (Expr::Literal(_), Event::Private)) {
                            return None;
                        }
                        next += 1;
                    }
                }
                Step::Unless { test, target }
                    if (self.input..next).contains(test) && forward(*target) =>
                {
                    ()
                }
                Step::Jump(target) if forward(*target) => (),
                _ => return None,
            }
        }
        if next != d.cells.len() || *slot > next {
            return None;
        }
        let control = compact(&d.steps[self.pc..], self.pc);
        // Packing a short call can cost more than its original control.
        // Only add a group specialization if each replay saves steps.
        if matches!(self.inputs, Inputs::Group(_)) && control.len() + transfers >= end - self.pc {
            return None;
        }
        Some(Body {
            depth: d.depth,
            inputs: self.inputs,
            input: self.input,
            numeric: self.numeric,
            control,
            result: *slot,
            output: *output,
        })
    }
}

fn closed_expr(expr: &Expr, input: usize, next: usize) -> bool {
    let local = |e| closed_expr(e, input, next);
    match expr {
        Expr::Literal(_) => true,
        Expr::Read(i) => input < *i && *i <= next,
        Expr::Binary(_, a, b) => local(a) && local(b),
        Expr::Branch(c, a, b) => local(c) && local(a) && local(b),
        Expr::Ascribe(_, a) | Expr::Display(a) | Expr::Abort(a) => local(a),
        _ => false,
    }
}

// Record jump targets before coalescing adjacent initializers. Both
// branches and a jump to the result copy use offsets in the compact tape.
fn compact(steps: &[Step], pc: usize) -> Box<[Step]> {
    let mut positions = vec![0; steps.len() + 1];
    for step in steps {
        if let Step::Jump(to) | Step::Unless { target: to, .. } = step {
            positions[*to - pc] = usize::MAX;
        }
    }
    let mut control = Vec::new();
    for (i, step) in steps.iter().enumerate() {
        let target = positions[i] == usize::MAX;
        positions[i] = control.len();
        match step {
            Step::Eval(slot) => {
                if !target && let Some(Step::EvalRange { end, .. }) = control.last_mut() {
                    *end = slot + 1;
                } else {
                    control.push(Step::EvalRange {
                        start: *slot,
                        end: slot + 1,
                    });
                }
            }
            _ => control.push(step.clone()),
        }
    }
    positions[steps.len()] = control.len();
    for step in &mut control {
        if let Step::Jump(to) | Step::Unless { target: to, .. } = step {
            *to = positions[*to - pc];
        }
    }
    control.into_boxed_slice()
}

impl Body {
    fn emit(&self, d: &mut Driver<'_>, sources: &[usize]) -> Data {
        d.steps.reserve(self.control.len() + sources.len() + 1);
        for (i, &from) in sources.iter().enumerate() {
            d.steps.push(Step::Set {
                to: self.input + i,
                from,
            });
        }
        let offset = d.steps.len();
        for step in &self.control {
            d.steps.push(match *step {
                Step::EvalRange { .. } | Step::Primitive(_) => step.clone(),
                Step::Jump(to) => Step::Jump(to + offset),
                Step::Unless { test, target } => Step::Unless {
                    test,
                    target: target + offset,
                },
                _ => unreachable!("validated scalar control"),
            });
        }
        self.copy_out(d)
    }

    // Nothing outside the body can retain a read of its scratch registers.
    fn copy_out(&self, d: &mut Driver<'_>) -> Data {
        d.store(self.output, Expr::Read(self.result))
    }
}

#[cfg(test)]
mod tests;
