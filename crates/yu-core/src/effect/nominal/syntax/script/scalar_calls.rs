//! Reuse closed scalar and tuple code and literal records in this script.
//! Only local control edges are replayed. Eval still executes the
//! body on every call without pushing a VM call or handler frame.
use super::{
    bindings::{Definition, Param},
    *,
};

mod inline;
mod inputs;
mod tree;
use inputs::{Inputs, Layout};
use tree::Tree;

#[derive(Default)]
pub(super) struct Cache {
    // A fixed argument never evicts the layout for all-variable calls.
    // Keep just one literal layout per body and numeric mode, regardless
    // of the number or size of the different values seen at call sites.
    bodies: rustc_hash::FxHashMap<(Node, Layout, bool), Entry>,
}

enum Entry {
    First(Inputs),
    Ready(Rc<Body>),
    Unsupported,
}

pub(super) enum Action {
    Compile(Option<Start>),
    Reuse(Data),
}

pub(super) struct Start {
    layout: Layout,
    inputs: Inputs,
    first_body: usize,
    input: usize,
    pc: usize,
    ties: usize,
    flows: usize,
    numeric: Option<Rc<rows::arithmetic::Selection>>,
}

struct Body {
    inputs: Inputs,
    depth: usize,
    input: usize,
    code: Code,
    numeric: Option<Rc<rows::arithmetic::Selection>>,
}

struct Output {
    slot: usize,
    tag: registers::ScalarTag,
}

enum Code {
    Shared(Box<[Step]>, Output),
    Inline(inline::Template, Tree<Output>),
    Record(String, Rc<Fields>),
}

impl Driver<'_> {
    pub(super) fn scalar_call(&mut self, f: &Definition, local: &mut Env) -> Action {
        let ordinary = Action::Compile(None);
        // A local helper can be instantiated in several outer calls.
        // Admit only definitions with no free names or lifted dictionaries.
        // The parameter layout, numeric selection and emitted reads are
        // still checked exactly as for a module-level definition.
        if (!f.module_binding
            && (!f.references.is_empty()
                || f.lifted.get().is_some()
                || !f.clauses.is_empty()
                || local.marker.is_some()))
            || f.params.is_empty()
            || f.receiver.is_some()
            || f.recursive.get()
            || self.effects.in_box
            || local.names.len() != f.params.len()
            || local.role_slots.is_some()
            || local.slot_stamp.is_some()
            || local.representations.is_some()
            || local.peers.is_some()
        {
            return ordinary;
        }
        let result = f.inferred.get().and_then(|s| s.pure_result(f.params.len()));
        let tuple = matches!(result, Some(rows::PureResult::Tuple));
        let layout = match result {
            Some(rows::PureResult::Scalar | rows::PureResult::Tuple) => {
                let Some(layout) = Layout::classify(local) else {
                    return ordinary;
                };
                layout
            }
            // No variable input copies for speculative product calls.
            Some(rows::PureResult::ClosedNominal)
                if f.module_binding && local.names.values().all(literal) =>
            {
                Layout::LiteralRecord
            }
            _ => return ordinary,
        };
        let tuple = tuple || layout == Layout::Tuple;
        if tuple && (local.result_choices.is_some() || local.marker.is_some()) {
            return ordinary;
        }
        if !f
            .params
            .iter()
            .all(|p| matches!(p, Param::Pattern { node, .. } if self.parameters.contains_key(node)))
        {
            return ordinary;
        }
        let key = (f.body.clone(), layout, local.numeric.is_some());
        let inputs = match self.scalar_calls.bodies.get(&key) {
            Some(Entry::Unsupported) => return ordinary,
            Some(Entry::Ready(b)) => {
                if b.numeric != local.numeric {
                    return ordinary;
                }
                let Some(sources) = b.inputs.sources(local) else {
                    return ordinary;
                };
                // A deeper expansion has to pass with_call's limit itself.
                if self.depth <= b.depth {
                    let b = Rc::clone(b);
                    return Action::Reuse(b.emit(self, &sources));
                }
                Inputs::new(local, layout)
            }
            Some(Entry::First(inputs)) => {
                if inputs.sources(local).is_none() {
                    return ordinary;
                }
                let Some(Entry::First(inputs)) = self.scalar_calls.bodies.remove(&key) else {
                    unreachable!()
                };
                Some(inputs)
            }
            None if tuple || matches!(layout, Layout::Fixed | Layout::LiteralRecord) => {
                // A tuple can need many input transfers. Only reserve them
                // after the same layout (including literals) appears twice.
                if let Some(inputs) = Inputs::new(local, layout) {
                    self.scalar_calls.bodies.insert(key, Entry::First(inputs));
                }
                return ordinary;
            }
            None => Inputs::new(local, layout),
        };
        let Some(inputs) = inputs else {
            return ordinary;
        };
        let input = self.cells.len();
        inputs.bind(self, local);
        Action::Compile(Some(Start {
            layout,
            inputs,
            first_body: self.cells.len(),
            input,
            pc: self.steps.len(),
            ties: self.weak.ties.len(),
            flows: self.flow_count(),
            numeric: local.numeric.clone(),
        }))
    }
}

fn literal(value: &Data) -> bool {
    matches!(value, Data::Scalar(_, Expr::Literal(_)))
}

impl Start {
    pub(super) fn finish(self, d: &mut Driver<'_>, f: &Definition, result: Data) -> Data {
        let key = (f.body.clone(), self.layout, self.numeric.is_some());
        let body = self.closed(d, &result);
        let value = match body.as_ref().map(|b| &b.code) {
            Some(Code::Shared(_, output)) => output.copy_out(d),
            _ => result,
        };
        let entry = body.map_or(Entry::Unsupported, |b| Entry::Ready(Rc::new(b)));
        d.scalar_calls.bodies.insert(key, entry);
        value
    }

    fn closed(self, d: &Driver<'_>, value: &Data) -> Option<Body> {
        if self.ties != d.weak.ties.len() {
            return None;
        }
        let code = if let Data::Record(Some(name), fields) = value {
            // Every nonliteral input would have reserved a private cell.
            // Require an empty emission and no reference, closure or read
            // anywhere in the record. The fixed key compares every literal.
            if self.layout != Layout::LiteralRecord
                || self.input != d.cells.len()
                || self.pc != d.steps.len()
                || self.flows != d.flow_count()
                || value.is_reference()
                || !fields.values().all(literal)
            {
                return None;
            }
            Code::Record(name.clone(), fields.clone())
        } else {
            self.private_code(d, value)?
        };
        Some(Body {
            depth: d.depth,
            inputs: self.inputs,
            input: self.input,
            numeric: self.numeric,
            code,
        })
    }

    fn private_code(&self, d: &Driver<'_>, value: &Data) -> Option<Code> {
        let end = d.steps.len();
        let mut next = self.first_body;
        // An inferred result needs its own constraints at every use. Keep
        // mutable state and back edges in fresh storage as well.
        let mut fresh =
            matches!(value, Data::Inferred(..) | Data::Tuple(_)) || self.layout == Layout::Tuple;
        // Reads are one-based, Eval slots zero-based.
        let steps = &d.steps[self.pc..];
        if steps.is_empty() || (fresh && steps.len() > inline::LIMIT) {
            return None;
        }
        let output = Tree::output(value, self.input, d.cells.len())?;
        let initializers = d.cells.tail(next)?;
        let mut cells = initializers.iter().zip(&d.publish[next..]);
        for (pc, step) in d.steps.iter().enumerate().skip(self.pc) {
            let local = |target| (self.pc..=end).contains(&target);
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
                // Never relocate a write onto a caller's argument, even
                // if multiple arguments name the same register.
                Step::Set { to, from }
                    if (self.first_body..next).contains(to)
                        && (self.input..next).contains(from) =>
                {
                    fresh = true;
                }
                Step::Unless { test, target }
                    if (self.input..next).contains(test) && local(*target) =>
                {
                    fresh |= *target <= pc;
                }
                Step::Jump(target) if local(*target) => fresh |= *target <= pc,
                _ => return None,
            }
        }
        if next != d.cells.len() {
            return None;
        }
        // Keep the existing threshold for sharing scratch registers.
        // When transfers would dominate, reuse just the lowering, with
        // fresh destinations and direct reads of this call's arguments.
        let transfers = self.first_body - self.input + 1;
        let shared =
            (!fresh && steps.len() >= 4 && steps.len() > transfers && self.flows == d.flow_count())
                .then(|| compact(steps, self.pc))
                .filter(|control| {
                    matches!(self.inputs, Inputs::Single(_))
                        || control.len() + transfers < steps.len()
                });
        match shared {
            Some(control) => {
                let Tree::Leaf(scalar) = output else {
                    return None;
                };
                Some(Code::Shared(control, scalar))
            }
            // Bound the retained snapshot, including small scalar folds
            // that cannot use shared registers.
            None if steps.len() <= 4 || (fresh && steps.len() <= inline::LIMIT) => {
                Some(Code::Inline(
                    inline::Template::new(
                        self.pc,
                        steps,
                        initializers,
                        d.scalar_flows(self.flows),
                    )?,
                    output,
                ))
            }
            None => None,
        }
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
        let (control, output) = match &self.code {
            Code::Shared(control, output) => (control, output),
            Code::Inline(template, output) => return template.emit(d, self.input, sources, output),
            Code::Record(name, fields) => return Data::Record(Some(name.clone()), fields.clone()),
        };
        d.steps.reserve(control.len() + sources.len() + 1);
        for (i, &from) in sources.iter().enumerate() {
            d.steps.push(Step::Set {
                to: self.input + i,
                from,
            });
        }
        let offset = d.steps.len();
        for step in control {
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
        output.copy_out(d)
    }
}

impl Output {
    // Nothing outside the body can retain a read of its scratch registers.
    fn copy_out(&self, d: &mut Driver<'_>) -> Data {
        self.tag.data(d.push(Expr::Read(self.slot), Event::Private))
    }
}

#[cfg(test)]
mod tests;
