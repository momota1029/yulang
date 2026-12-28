//! Emit stack instructions and interval edges together. The input
//! occupies local zero. Each completed binding leaves one local below
//! the temporary operands of the next expression.
use super::{
    Base, Diagnostic, Error, Expr, Function, Instruction as I, Program, Union,
    cases::Layout,
    infer::{self, Call, Precision, System},
    shape::{self, Place, Shape},
    specialize,
};

// Private initializers keep their inferred representation before any
// executable entries or specialized call tables are allocated.
pub(crate) struct Solved {
    bodies: Bodies,
    public: usize,
}

enum Bodies {
    Functions {
        signatures: Vec<infer::Profile>,
        code: Vec<(Vec<I>, usize)>,
        rows: Vec<infer::Function>,
        layouts: super::image::Layouts,
    },
    Scalars {
        // InitializerMasks.apply_lower. No body uses its dummy
        // argument and every input is allowed, including at entry 0.
        returns: Vec<Union>,
        code: Vec<Vec<I>>,
        stops: Vec<usize>,
    },
}

impl Solved {
    pub(super) fn link(
        self,
        cache: Option<(&specialize::Cache, &mut specialize::Cache)>,
    ) -> Result<Program, Diagnostic> {
        let public = self.public;
        let (executable, signatures) = match self.bodies {
            Bodies::Functions {
                code,
                rows,
                layouts,
                mut signatures,
            } => {
                let executable = specialize::link(code, rows, &signatures, layouts, public, cache)?;
                signatures.truncate(public);
                // Drop the private table before returning the public signatures.
                if public < signatures.capacity() / 2 {
                    signatures.shrink_to_fit();
                }
                (executable, signatures)
            }
            Bodies::Scalars {
                code,
                stops,
                returns,
            } => {
                debug_assert!(cache.is_none() && public == 1);
                let entry = infer::Profile::Scalar(infer::Signature {
                    lower: returns[0],
                    upper: Union::ALL,
                    forwards: false,
                });
                (specialize::scalars(code, &returns, stops)?, vec![entry])
            }
        };
        Ok(Program {
            executable,
            #[cfg(feature = "syntax")]
            relocation: None,
            signatures,
        })
    }
}

#[cfg(feature = "syntax")]
impl Solved {
    // RegisterCalls.ordered_subset. Every retained call belongs to
    // the physical prefix, before the constraints without a VM call.
    // A failure here must still try ordinary specialization: a stop
    // could prune the offending edge.
    pub(super) fn ordered(&self) -> bool {
        let Bodies::Functions {
            code,
            rows,
            signatures,
            ..
        } = &self.bodies
        else {
            // independent checked every read against its own prefix.
            return true;
        };
        super::image::check_order(code.len(), self.initializers(), |i, ready, todo| {
            let (code, invocations) = &code[i];
            if i >= self.public && signatures[i].apply(Union::atom(Base::Bool)).is_none() {
                return false;
            }
            todo.extend(rows[i].calls[..*invocations].iter().map(|call| call.target));
            super::image::available(code, ready)
        })
        .is_ok()
    }

    pub(super) fn public_count(&self) -> usize {
        self.public
    }

    pub(super) fn initializers(&self) -> usize {
        let total = match &self.bodies {
            Bodies::Scalars { returns, .. } => returns.len(),
            Bodies::Functions { signatures, .. } => signatures.len(),
        };
        total - self.public
    }

    pub(crate) fn solved_types(&self) -> impl Fn(usize) -> Option<Union> + '_ {
        move |i| match &self.bodies {
            Bodies::Scalars { returns, .. } => returns[self.public..].get(i).copied(),
            Bodies::Functions { signatures, .. } => signatures[self.public..]
                .get(i)?
                .scalar()?
                .apply(Union::atom(Base::Bool)),
        }
    }
}

pub(super) fn compile(
    functions: Vec<Function>,
    module: Option<&[super::Binding]>,
    roles: Option<super::demands::Plan>,
    links: super::Links,
    cache: Option<(&specialize::Cache, &mut specialize::Cache)>,
) -> Result<Program, Diagnostic> {
    let mode = if cache.is_some() {
        Mode::Incremental
    } else {
        Mode::General
    };
    solve(
        functions,
        module.map(super::Bindings::Table),
        roles,
        links,
        mode,
    )?
    .link(cache)
}

// Only the script entry remaps every private interval error to the
// enclosing module. An incremental key also needs the erased calls.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Mode {
    General,
    Script,
    Incremental,
}

fn independent(expr: &Expr, available: usize) -> bool {
    let closed = |e: &Expr| independent(e, available);
    match expr {
        Expr::Literal(_) | Expr::Action(_) => true,
        Expr::Read(slot) => (1..=available).contains(slot),
        Expr::Binary(_, a, b) | Expr::Numeric(_, _, a, b) => closed(a) && closed(b),
        Expr::Branch(c, a, b) => closed(c) && closed(a) && closed(b),
        Expr::Select(arms, rest) => {
            arms.iter().all(|(c, a)| closed(c) && closed(a)) && closed(rest)
        }
        Expr::Index(span, key) => span.count == 0 && closed(key),
        Expr::Ascribe(_, x) | Expr::Display(x) | Expr::Abort(x) | Expr::Format(_, x) => closed(x),
        Expr::Call(..)
        | Expr::Capture(_)
        | Expr::CapturedIndex(..)
        | Expr::Make(..)
        | Expr::Case(..) => false,
    }
}

pub(super) fn solve(
    mut functions: Vec<Function>,
    module: Option<super::Bindings<'_>>,
    mut roles: Option<super::demands::Plan>,
    mut links: super::Links,
    mode: Mode,
) -> Result<Solved, Diagnostic> {
    let public = functions.len();
    let private = public == 1 && module.is_some() && mode != Mode::Incremental && roles.is_none();
    if private
        && mode == Mode::Script
        && matches!(functions[0].body, Expr::Literal(_))
        && functions[0]
            .bindings
            .iter()
            .enumerate()
            .all(|(i, expr)| independent(expr, i))
    {
        return direct::solve(functions.pop().unwrap(), links);
    }
    let bindings = module.unwrap_or(super::Bindings::Table(&[]));
    let heads = if module.is_none() {
        shape::resolve(&functions)?
    } else {
        shape::resolve_scoped(&functions, module, &links)?
    };
    let mut layouts = std::collections::BTreeMap::new();
    let widen = functions
        .iter()
        .any(|f| f.body.may_widen() || f.bindings.iter().any(Expr::may_widen));
    // The initializer functions are private and numbered directly after
    // the public ones. Stream their bodies without building a second table.
    let initializers = if module.is_some() {
        std::mem::take(&mut functions[0].bindings)
    } else {
        Vec::new()
    };
    let count = public + initializers.len();
    let bodies = functions
        .into_iter()
        .chain(initializers.into_iter().map(|body| Function {
            bindings: Vec::new(),
            body,
        }));
    // Incremental body keys include every erased import. Retain the
    // full call table there, and for multi-function or role inference.
    let mut fixed = if private {
        fixed::Fixed::new(count - public, &links)
    } else {
        fixed::Fixed::default()
    };
    let mut pending = Vec::with_capacity(if widen { count } else { 0 });
    let mut graph = System::default();
    let mut shared = capture::Spans::default();
    let mut rows = Vec::with_capacity(count);
    let mut code = Vec::with_capacity(count);
    let mut slots = Vec::new();

    for (i, function) in bodies.enumerate() {
        let body = if i >= public {
            match fixed.lower(i - public, function.body) {
                Ok((lower, instructions)) => {
                    rows.push(infer::Function {
                        fixed: Some(lower),
                        range: graph.len()..graph.len(),
                        result: Place::scalar(graph.len()),
                        calls: Vec::new(),
                    });
                    if widen {
                        pending.push(Vec::new());
                    }
                    code.push((instructions, 0));
                    continue;
                }
                Err(body) => body,
            }
        } else {
            function.body
        };
        let arg = graph.len();
        slots.clear();
        slots.push(Place::scalar(graph.fresh(Union::NEVER)));
        let mut frame = Frame {
            heads: &heads,
            public,
            shared: &mut shared,
            fixed: &fixed,
            bindings,
            module_frame: module.is_some() && (i == 0 || i >= public),
            layouts: &mut layouts,
            graph: &mut graph,
            slots,
            lists: Default::default(),
            precision: widen.then(Vec::new),
            calls: Vec::new(),
            constraints: Vec::new(),
            code: Vec::with_capacity(initial_capacity(&body)),
        };
        let diagnostic = |error| Diagnostic { function: i, error };
        for rhs in function.bindings {
            let src = frame.emit(rhs).map_err(diagnostic)?;
            let dest = frame.alloc(src.shape);
            frame.connect(src, dest);
            frame.slots.push(dest);
        }
        let result = frame.emit(body).map_err(diagnostic)?;
        if let Some(plan) = &mut roles {
            plan.record(i, &mut frame.slots);
        }
        slots = frame.slots;
        frame.code.push(I::Return);
        // Real operands occupy a dense prefix. Erased calls contribute
        // SCC dependencies and interval bounds, but no VM operands.
        if let Some(ops) = frame.precision {
            pending.push(ops);
        }
        code.push((frame.code, frame.calls.len()));
        if frame.calls.is_empty() {
            frame.calls = frame.constraints;
        } else {
            frame.calls.extend(frame.constraints);
        }
        rows.push(infer::Function {
            fixed: None,
            range: arg..frame.graph.len(),
            result,
            calls: frame.calls,
        });
    }
    // No head or local slot is consulted by interval propagation.
    drop(heads);
    drop(slots);
    drop(fixed);
    shared.append(&mut graph, &mut rows, public);
    // The script records initializer offsets. Keep these constraints
    // private to inference, with no invocation or additional VM read.
    for (first, other) in links.equal.iter_mut().chain(&mut links.flow) {
        *first += public;
        *other += public;
    }
    let mut signatures = graph.solve(&rows, roles, &pending, &mut code, &links)?;
    // Span summaries have no runtime bodies or public signatures.
    signatures.truncate(code.len());
    rows.truncate(code.len());
    Ok(Solved {
        bodies: Bodies::Functions {
            code,
            rows,
            layouts,
            signatures,
        },
        public,
    })
}

// Count the outer expression and Return, assuming one opcode per
// operand. Look through one annotation without traversing the tree.
fn initial_capacity(body: &Expr) -> usize {
    let (expr, cast) = match body {
        Expr::Ascribe(ty, inner) => (&**inner, usize::from(ty.widening().is_some())),
        _ => (body, 0),
    };
    cast + match expr {
        Expr::Binary(..) | Expr::Numeric(..) => 4,
        Expr::Branch(..) => 6,
        // Each arm adds a test, two jumps and the branch value.
        Expr::Select(arms, _) => 4 * arms.len() + 2,
        Expr::Call(..)
        | Expr::CapturedIndex(..)
        | Expr::Index(..)
        | Expr::Format(..)
        | Expr::Display(..)
        | Expr::Abort(..) => 3,
        _ => 2,
    }
}

struct Frame<'a> {
    heads: &'a [Shape],
    shared: &'a mut capture::Spans,
    fixed: &'a fixed::Fixed,
    public: usize,
    bindings: super::Bindings<'a>,
    module_frame: bool,
    layouts: &'a mut std::collections::BTreeMap<usize, std::sync::Arc<Layout>>,
    graph: &'a mut System,
    slots: Vec<Place>,
    lists: std::collections::HashMap<(bool, super::ListSpan), usize>,
    precision: Option<Vec<Precision>>,
    calls: Vec<Call>,
    constraints: Vec<Call>,
    code: Vec<I>,
}

impl Frame<'_> {
    fn alloc(&mut self, shape: Shape) -> Place {
        let first = self.graph.len();
        for _ in 0..shape.width() {
            self.graph.fresh(Union::NEVER);
        }
        Place { first, shape }
    }

    fn connect(&mut self, src: Place, dest: Place) {
        if src.shape != Shape::Bottom {
            debug_assert_eq!(src.shape, dest.shape);
            for j in 0..src.shape.width() {
                self.graph.edge(src.first + j, dest.first + j);
            }
        }
    }

    fn annotate(&mut self, input: usize, ty: Union) {
        self.graph.require(input, ty.downward());
        if let Some(to) = ty.widening() {
            self.code.push(I::Cast(to));
        }
    }

    fn scalar(&mut self, expr: Expr) -> Result<usize, Error> {
        self.emit(expr)?.input()
    }

    // At a specialized homogeneous operator, the next receiver and
    // previous result share the same demand. Avoid an interval slot
    // for each private result, retaining every instruction in order.
    // See Fresh.RoleDemand.chain and Fresh.RoleDemand.project.
    fn operands(
        &mut self,
        op: super::Op,
        ty: Union,
        left: Expr,
        right: Expr,
        homogeneous: bool,
    ) -> Result<(), Error> {
        match left {
            Expr::Binary(inner, a, b) if homogeneous && inner == op => {
                self.operands(op, ty, *a, *b, true)?;
            }
            e => {
                let slot = self.scalar(e)?;
                self.graph.require(slot, ty);
            }
        }
        let slot = self.scalar(right)?;
        self.graph.require(slot, ty);
        self.code.push(I::Op(op));
        Ok(())
    }

    fn numeric(&mut self, op: super::Op, minimum: Base, a: Expr, b: Expr) -> Result<Place, Error> {
        let left = self.scalar(a)?;
        let right = self.scalar(b)?;
        let result = self.graph.fresh(Union::NEVER);
        self.precision.as_mut().unwrap().push(Precision::new(
            op,
            minimum,
            left,
            right,
            result,
            self.code.len(),
        )?);
        self.code.push(I::Op(op));
        Ok(Place::scalar(result))
    }

    fn emit(&mut self, expr: Expr) -> Result<Place, Error> {
        Ok(match expr {
            Expr::Literal(v) => {
                let slot = self.graph.fresh(Union::atom(v.kind()));
                self.code.push(I::Push(v));
                Place::scalar(slot)
            }
            Expr::Action(action) => {
                let slot = self.graph.fresh(action.result);
                self.code.push(I::Action(action));
                Place::scalar(slot)
            }
            Expr::Read(i) if self.module_frame && i > 0 => self.capture(i - 1)?,
            Expr::Capture(pos) => self.capture(self.bindings.value(pos)?)?,
            Expr::Read(i) => {
                self.code.push(I::Load(i));
                *self.slots.get(i).ok_or(Error::Unbound(i))?
            }
            Expr::Call(target, a) => {
                let shape = *self.heads.get(target).ok_or(Error::MissingTarget(target))?;
                let arg = self.scalar(*a)?;
                self.code.push(I::Invoke(self.calls.len()));
                let out = self.alloc(shape);
                self.calls.push(Call {
                    target,
                    arg,
                    out: out.first,
                });
                out
            }
            Expr::Binary(op, a, b) if self.precision.is_some() && op.types().0 == Base::Int => {
                self.numeric(op, Base::Int, *a, *b)?
            }
            Expr::Numeric(op, minimum, a, b) => self.numeric(op, minimum, *a, *b)?,
            Expr::Binary(op, a, b) => {
                let (input, result) = op.types();
                let ty = Union::atom(input).downward();
                self.operands(op, ty, *a, *b, input == result)?;
                Place::scalar(self.graph.fresh(Union::atom(result)))
            }
            Expr::Branch(test, yes, no) => {
                let (left, right) = self.branch(*test, *yes, *no, |f, a| f.emit(a))?;
                self.join(left, right)?
            }
            Expr::Select(rows, fallback) => {
                // Integer.lower builds a right-associated branch tree.
                // Emit in source order, then join in exactly its postorder.
                let mut exits = Vec::with_capacity(rows.len());
                for (gate, body) in rows {
                    exits.push(self.guarded(gate, body, Self::emit)?);
                }
                let mut rest = self.emit(*fallback)?;
                for (left, skip) in exits.into_iter().rev() {
                    self.code[skip] = I::Jump(self.code.len());
                    rest = self.join(left, rest)?;
                }
                rest
            }
            Expr::Make(layout, tag, arg) => self.make(layout, tag, arg)?,
            Expr::Case(plan, input) => self.dispatch(&plan, *input)?,
            Expr::CapturedIndex(pos, key) => {
                let Some(super::Binding::List(span, annotation)) = self.bindings.get(pos) else {
                    return Err(Error::Unbound(pos));
                };
                let result = self.captured_index(span, *key)?;
                if let Some(ty) = annotation {
                    self.annotate(result.input()?, ty);
                    Place {
                        first: self.graph.fresh(ty),
                        shape: Shape::declared(ty),
                    }
                } else {
                    result
                }
            }
            Expr::Index(span, key) if self.module_frame && span.count > 0 => {
                self.captured_index(span, *key)?
            }
            Expr::Index(span, key) => {
                let pos = self.scalar(*key)?;
                self.graph.require(pos, Union::atom(Base::Int));
                // Fresh.Interval.UnionFlow.ListSpan.shared_reads. All consumers
                // see the same lower bound. Add each element edge just once.
                let center = if let Some(&i) = self.lists.get(&(false, span)) {
                    i
                } else {
                    let slots = span.slots(&self.slots).ok_or(Error::Unbound(span.start))?;
                    let i = self.graph.fresh(Union::NEVER);
                    for slot in slots {
                        self.graph.edge(slot.input()?, i);
                    }
                    self.lists.insert((false, span), i);
                    i
                };
                self.code.push(I::Index(span));
                Place::scalar(center)
            }
            Expr::Ascribe(ty, expr) => {
                let input = self.scalar(*expr)?;
                self.annotate(input, ty);
                Place {
                    first: self.graph.fresh(ty),
                    shape: Shape::declared(ty),
                }
            }
            Expr::Format(spec, a) => {
                let input = self.scalar(*a)?;
                if spec.integer() {
                    self.graph.require(input, Union::atom(Base::Int));
                }
                self.code.push(I::Format(spec));
                Place::scalar(self.graph.fresh(Union::atom(Base::Str)))
            }
            Expr::Display(a) => {
                self.scalar(*a)?;
                self.code.push(I::Display);
                Place::scalar(self.graph.fresh(Union::atom(Base::Str)))
            }
            Expr::Abort(a) => {
                let msg = self.scalar(*a)?;
                self.graph.require(msg, Union::atom(Base::Str));
                self.code.push(I::Stop);
                let out = self.graph.fresh(Union::NEVER);
                self.graph.require(out, Union::NEVER);
                Place {
                    first: out,
                    shape: Shape::Bottom,
                }
            }
        })
    }

    fn join(&mut self, left: Place, right: Place) -> Result<Place, Error> {
        let out = self.alloc(left.shape.join(right.shape)?);
        self.connect(left, out);
        self.connect(right, out);
        Ok(out)
    }

    fn branch<T, R>(
        &mut self,
        test: Expr,
        yes: T,
        no: T,
        emit: impl Fn(&mut Self, T) -> Result<R, Error>,
    ) -> Result<(R, R), Error> {
        let (left, skip) = self.guarded(test, yes, &emit)?;
        let right = emit(self, no)?;
        self.code[skip] = I::Jump(self.code.len());
        Ok((left, right))
    }

    fn guarded<T, R>(
        &mut self,
        test: Expr,
        yes: T,
        emit: impl FnOnce(&mut Self, T) -> Result<R, Error>,
    ) -> Result<(R, usize), Error> {
        let cond = self.scalar(test)?;
        self.graph.require(cond, Union::atom(Base::Bool));
        let guard = self.code.len();
        self.code.push(I::JumpUnless(0));
        let left = emit(self, yes)?;
        let skip = self.code.len();
        self.code.push(I::Jump(0));
        self.code[guard] = I::JumpUnless(self.code.len());
        Ok((left, skip))
    }
}

mod capture;
mod direct;
mod dispatch;
mod fixed;
