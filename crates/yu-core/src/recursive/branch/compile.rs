//! Emit stack instructions and interval edges together. The input
//! occupies local zero. Each completed binding leaves one local below
//! the temporary operands of the next expression.
use super::{
    Base, Diagnostic, Error, Expr, Function, Instruction as I, Program, Union,
    cases::{Input, Plan},
    infer::{self, Call, System},
    specialize,
};

pub(super) fn compile(functions: Vec<Function>) -> Result<Program, Diagnostic> {
    let mut graph = System::default();
    let mut rows = Vec::with_capacity(functions.len());
    let mut code = Vec::with_capacity(functions.len());
    let count = functions.len();
    for (i, function) in functions.into_iter().enumerate() {
        let arg = graph.fresh(Union::NEVER);
        let mut frame = Frame {
            count,
            graph: &mut graph,
            slots: vec![arg],
            calls: Vec::new(),
            constraints: Vec::new(),
            code: Vec::new(),
        };
        let diagnostic = |error| Diagnostic { function: i, error };
        for rhs in function.bindings {
            let src = frame.emit(rhs).map_err(diagnostic)?;
            let dest = frame.graph.fresh(Union::NEVER);
            frame.graph.edge(src, dest);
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
    let executable = specialize::link(code, rows, &signatures);
    Ok(Program {
        executable,
        signatures,
    })
}

struct Frame<'a> {
    count: usize,
    graph: &'a mut System,
    slots: Vec<usize>,
    calls: Vec<Call>,
    constraints: Vec<Call>,
    code: Vec<I>,
}

impl Frame<'_> {
    fn emit(&mut self, expr: Expr) -> Result<usize, Error> {
        Ok(match expr {
            Expr::Literal(v) => {
                let slot = self.graph.fresh(Union::atom(v.kind()));
                self.code.push(I::Push(v));
                slot
            }
            Expr::Action(action) => {
                let slot = self.graph.fresh(action.result);
                self.code.push(I::Action(action));
                slot
            }
            Expr::Read(i) => {
                self.code.push(I::Load(i));
                *self.slots.get(i).ok_or(Error::Unbound(i))?
            }
            Expr::Call(target, a) => {
                if target >= self.count {
                    return Err(Error::MissingTarget(target));
                }
                let arg = self.emit(*a)?;
                self.code.push(I::Invoke(self.calls.len()));
                let out = self.graph.fresh(Union::NEVER);
                self.calls.push(Call { target, arg, out });
                out
            }
            Expr::Binary(op, a, b) => {
                let left = self.emit(*a)?;
                let right = self.emit(*b)?;
                let (input, result) = op.types();
                self.graph.require(left, Union::atom(input));
                self.graph.require(right, Union::atom(input));
                self.code.push(I::Op(op));
                self.graph.fresh(Union::atom(result))
            }
            Expr::Branch(test, yes, no) => {
                let (left, right) = self.branch(*test, *yes, *no, |f, a| f.emit(a))?;
                let out = self.graph.fresh(Union::NEVER);
                self.graph.edge(left, out);
                self.graph.edge(right, out);
                out
            }
            Expr::Case(plan, input) => self.dispatch(&plan, *input)?,
            Expr::Display(a) => {
                self.emit(*a)?;
                self.code.push(I::Display);
                self.graph.fresh(Union::atom(Base::Str))
            }
            Expr::Abort(a) => {
                let msg = self.emit(*a)?;
                self.graph.require(msg, Union::atom(Base::Str));
                self.code.push(I::Stop);
                let out = self.graph.fresh(Union::NEVER);
                self.graph.require(out, Union::NEVER);
                out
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
        let cond = self.emit(test)?;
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

    fn dispatch(
        &mut self,
        plan: &Plan,
        input: Input<Box<super::action::Closed>>,
    ) -> Result<usize, Error> {
        let first = self.graph.len();
        for _ in 0..plan.width {
            self.graph.fresh(Union::NEVER);
        }
        let out = self.graph.fresh(Union::NEVER);
        for arm in &plan.rows {
            if arm.target >= self.count {
                return Err(Error::MissingTarget(arm.target));
            }
            let arg = first + arm.slot;
            if arm.nullary {
                self.graph.seed(arg, Union::atom(Base::Bool));
            }
            self.constraints.push(Call {
                target: arm.target,
                arg,
                out,
            });
        }
        self.input(plan, first, out, input)?;
        Ok(out)
    }

    fn input(
        &mut self,
        plan: &Plan,
        first: usize,
        out: usize,
        input: Input<Box<super::action::Closed>>,
    ) -> Result<(), Error> {
        match input {
            Input::Make(k, arg) => {
                let arm = plan.select(k, arg.is_some()).map_err(Error::Case)?;
                let center = first + arm.slot;
                if let Some(value) = arg {
                    let src = self.emit(value)?;
                    self.graph.edge(src, center);
                } else {
                    self.code.push(I::Push(super::Value::Bit(false)));
                }
                self.code.push(I::Invoke(self.calls.len()));
                self.calls.push(Call {
                    target: arm.target,
                    arg: center,
                    out,
                });
            }
            Input::Branch(test, yes, no) => {
                self.branch(test, *yes, *no, |f, x| f.input(plan, first, out, x))?;
            }
        }
        Ok(())
    }
}
