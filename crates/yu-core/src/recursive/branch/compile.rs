//! Emit stack instructions and interval edges together. The input
//! occupies local zero. Each completed binding leaves one local below
//! the temporary operands of the next expression.
use super::{
    Base, Diagnostic, Error, Expr, Function, Instruction as I, Program, Union,
    cases::Layout,
    infer::{self, Call, System},
    shape::{self, Place, Shape},
    specialize,
};

pub(super) fn compile(functions: Vec<Function>) -> Result<Program, Diagnostic> {
    let heads = shape::resolve(&functions)?;
    let mut layouts = std::collections::BTreeMap::new();
    let mut graph = System::default();
    let mut rows = Vec::with_capacity(functions.len());
    let mut code = Vec::with_capacity(functions.len());

    for (i, function) in functions.into_iter().enumerate() {
        let arg = graph.fresh(Union::NEVER);
        let mut frame = Frame {
            heads: &heads,
            layouts: &mut layouts,
            graph: &mut graph,
            slots: vec![Place::scalar(arg)],
            lists: Default::default(),
            calls: Vec::new(),
            constraints: Vec::new(),
            code: Vec::new(),
        };
        let diagnostic = |error| Diagnostic { function: i, error };
        for rhs in function.bindings {
            let src = frame.emit(rhs).map_err(diagnostic)?;
            let dest = frame.alloc(src.shape);
            frame.connect(src, dest);
            frame.slots.push(dest);
        }
        let result = frame.emit(function.body).map_err(diagnostic)?;
        frame.code.push(I::Return);
        // Real operands occupy a dense prefix. Erased calls contribute
        // SCC dependencies and interval bounds, but no VM operands.
        code.push((frame.code, frame.calls.len()));
        frame.calls.extend(frame.constraints);
        rows.push(infer::Function {
            range: arg..frame.graph.len(),
            result,
            calls: frame.calls,
        });
    }
    let signatures = graph.solve(&rows)?;
    let executable = specialize::link(code, rows, &signatures, layouts);
    Ok(Program {
        executable,
        signatures,
    })
}

struct Frame<'a> {
    heads: &'a [Shape],
    layouts: &'a mut std::collections::BTreeMap<usize, std::sync::Arc<Layout>>,
    graph: &'a mut System,
    slots: Vec<Place>,
    lists: std::collections::HashMap<super::ListSpan, usize>,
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

    fn scalar(&mut self, expr: Expr) -> Result<usize, Error> {
        self.emit(expr)?.input()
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
            Expr::Binary(op, a, b) => {
                let left = self.scalar(*a)?;
                let right = self.scalar(*b)?;
                let (input, result) = op.types();
                self.graph.require(left, Union::atom(input));
                self.graph.require(right, Union::atom(input));
                self.code.push(I::Op(op));
                Place::scalar(self.graph.fresh(Union::atom(result)))
            }
            Expr::Branch(test, yes, no) => {
                let (left, right) = self.branch(*test, *yes, *no, |f, a| f.emit(a))?;
                let out = self.alloc(left.shape.join(right.shape)?);
                self.connect(left, out);
                self.connect(right, out);
                out
            }
            Expr::Make(layout, tag, arg) => self.make(layout, tag, arg)?,
            Expr::Case(plan, input) => self.dispatch(&plan, *input)?,
            Expr::Index(span, key) => {
                let pos = self.scalar(*key)?;
                self.graph.require(pos, Union::atom(Base::Int));
                // Fresh.Interval.UnionFlow.ListSpan.shared_reads. All consumers
                // see the same lower bound. Add each element edge just once.
                let center = if let Some(&i) = self.lists.get(&span) {
                    i
                } else {
                    let slots = span.slots(&self.slots).ok_or(Error::Unbound(span.start))?;
                    let i = self.graph.fresh(Union::NEVER);
                    for slot in slots {
                        self.graph.edge(slot.input()?, i);
                    }
                    self.lists.insert(span, i);
                    i
                };
                self.code.push(I::Index(span));
                Place::scalar(center)
            }
            Expr::Ascribe(ty, expr) => {
                let input = self.scalar(*expr)?;
                self.graph.require(input, ty);
                Place {
                    first: self.graph.fresh(ty),
                    shape: Shape::declared(ty),
                }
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

    fn branch<T, R>(
        &mut self,
        test: Expr,
        yes: T,
        no: T,
        emit: impl Fn(&mut Self, T) -> Result<R, Error>,
    ) -> Result<(R, R), Error> {
        let cond = self.scalar(test)?;
        self.graph.require(cond, Union::atom(Base::Bool));
        let guard = self.code.len();
        self.code.push(I::JumpUnless(0));
        let left = emit(self, yes)?;
        let skip = self.code.len();
        self.code.push(I::Jump(0));
        self.code[guard] = I::JumpUnless(self.code.len());
        let right = emit(self, no)?;
        self.code[skip] = I::Jump(self.code.len());
        Ok((left, right))
    }
}

mod dispatch;
