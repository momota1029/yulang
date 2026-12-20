//! Reuse the scalar initializer code of a closed call in this one script.
//! Only local control edges are replayed. Eval still executes the same
//! bytecode on every call and does not push a VM call or handler frame.
use super::{
    bindings::{Definition, Param},
    *,
};

#[derive(Default)]
pub(super) struct Cache {
    // A failed probe suppresses subsequent attempts for this key.
    bodies: rustc_hash::FxHashMap<(Node, Base, bool), Option<Rc<Body>>>,
}

pub(super) enum Action {
    Compile(Option<Start>),
    Reuse(Data),
}

pub(super) struct Start {
    base: Base,
    input: usize,
    pc: usize,
    ties: usize,
    numeric: Option<Rc<rows::arithmetic::Selection>>,
}

struct Body {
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
            || !matches!(f.params.as_slice(), [Param::Pattern { node, .. }] if self.parameters.contains_key(node))
            || f.receiver.is_some()
            || f.recursive.get()
            || self.effects.in_box
            || local.names.len() != 1
            || local.role_slots.is_some()
            || local.slot_stamp.is_some()
            || local.representations.is_some()
            || local.peers.is_some()
            || !f.inferred.get().is_some_and(|s| s.pure_scalar_call())
        {
            return ordinary;
        }
        let Some(Data::Scalar(base, Expr::Read(source))) = local.names.values_mut().next() else {
            return ordinary;
        };
        let key = (f.body.clone(), *base, local.numeric.is_some());
        if let Some(cached) = self.scalar_calls.bodies.get(&key) {
            let Some(b) = cached else {
                return ordinary;
            };
            if b.numeric != local.numeric {
                return ordinary;
            }
            // A deeper expansion has to pass with_call's limit itself.
            if self.depth <= b.depth {
                let b = Rc::clone(b);
                return Action::Reuse(b.emit(self, *source - 1));
            }
        }

        // Give the parameter its own slot, even when the first caller passed
        // the same register as a global referenced by the function body.
        let input = self.cells.len();
        self.push(Expr::Read(*source), Event::Private);
        *source = input + 1;
        Action::Compile(Some(Start {
            base: *base,
            input,
            pc: self.steps.len(),
            ties: self.weak.ties.len(),
            numeric: local.numeric.clone(),
        }))
    }
}

impl Start {
    pub(super) fn finish(self, d: &mut Driver<'_>, f: &Definition, result: Data) -> Data {
        let key = (f.body.clone(), self.base, self.numeric.is_some());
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
        let mut next = self.input + 1;
        // An input and a result copy make tiny bodies poor candidates.
        if end - self.pc < 4 || self.ties != d.weak.ties.len() || *slot < next {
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
        Some(Body {
            depth: d.depth,
            input: self.input,
            numeric: self.numeric,
            control: compact(&d.steps[self.pc..], self.pc),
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
    fn emit(&self, d: &mut Driver<'_>, from: usize) -> Data {
        d.steps.reserve(self.control.len() + 2);
        d.steps.push(Step::Set {
            to: self.input,
            from,
        });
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
