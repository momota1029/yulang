//! One literal entry and private scalar initializers. The eligibility
//! check excludes calls, nominal values and reads outside the prefix.
//! ClosedInitializers.heads_cover: scalar and bottom have the same width,
//! and an unforced arm transfers no tags. No separate head graph is needed.
use super::super::{Links, Op};
use super::{
    Base, Bodies, Diagnostic, Error, Expr, Function, I, Precision, Solved, System, Union, infer,
};

pub(super) fn solve(entry: Function, links: Links) -> Result<Solved, Diagnostic> {
    let count = entry.bindings.len() + 1;
    let widen = entry.body.may_widen() || entry.bindings.iter().any(Expr::may_widen);
    let mut linked = vec![false; count];
    for ((i, j), _) in links.pairs() {
        linked[i + 1] = true;
        linked[j + 1] = true;
    }
    let mut module = Module {
        widen,
        results: Vec::with_capacity(count),
        ..Module::default()
    };
    let mut code = Vec::with_capacity(count);
    for (i, expr) in std::iter::once(entry.body)
        .chain(entry.bindings)
        .enumerate()
    {
        let start = module.graph.len();
        let mut body = Vec::with_capacity(super::initial_capacity(&expr));
        let result = module
            .emit(expr, &mut body)
            .map_err(|error| Diagnostic { function: 0, error })?;
        body.push(I::Return);
        code.push(body);
        // A linked alias needs its own receiver. Additional incoming
        // tags at this position must never flow back into the producer.
        let result = if linked[i] {
            match result {
                Bound::Cell(src) if src < start => {
                    let out = module.graph.fresh(Union::NEVER);
                    module.graph.transfer(src, out);
                    Bound::Cell(out)
                }
                other => Bound::Cell(module.cell(other)),
            }
        } else {
            result
        };
        module.results.push(result);
    }
    drop(linked);
    for ((i, j), equal) in links.pairs() {
        let (Bound::Cell(a), Bound::Cell(b)) = (module.results[i + 1], module.results[j + 1])
        else {
            unreachable!("both endpoints were materialized");
        };
        module.graph.transfer(a, b);
        if equal {
            module.graph.transfer(b, a);
        }
    }
    module.graph.solve_module(&module.pending, &mut code)?;
    let signatures = module
        .results
        .into_iter()
        .map(|result| {
            let lower = match result {
                Bound::Fixed(ty) => ty,
                Bound::Cell(i) => module.graph.lower(i),
            };
            infer::Profile::Scalar(infer::Signature {
                lower,
                upper: Union::ALL,
                forwards: false,
            })
        })
        .collect();
    Ok(Solved {
        bodies: Bodies::Scalars {
            code,
            stops: module.stops,
        },
        signatures,
        public: 1,
    })
}

// Fixed describes the result mask, never the runtime value or effects.
// Reads copy this small descriptor. Only an unresolved operator, a
// transfer or an explicit stop needs storage in the interval graph.
#[derive(Clone, Copy)]
enum Bound {
    Fixed(Union),
    Cell(usize),
}

#[derive(Default)]
struct Module {
    graph: System,
    results: Vec<Bound>,
    widen: bool,
    pending: Vec<(usize, Precision)>,
    stops: Vec<usize>,
    exits: Vec<usize>,
}

impl Module {
    fn emit(&mut self, expr: Expr, code: &mut Vec<I>) -> Result<Bound, Error> {
        Ok(match expr {
            Expr::Literal(v) => {
                let ty = Union::atom(v.kind());
                code.push(I::Push(v));
                Bound::Fixed(ty)
            }
            Expr::Action(action) => {
                let ty = action.result;
                code.push(I::Action(action));
                Bound::Fixed(ty)
            }
            Expr::Read(i) => {
                code.push(I::Capture(i - 1));
                self.results[i]
            }
            Expr::Binary(op, a, b) => self.binary(op, None, *a, *b, code)?,
            Expr::Numeric(op, minimum, a, b) => self.binary(op, Some(minimum), *a, *b, code)?,
            Expr::Branch(test, yes, no) => {
                let mut result = Bound::Fixed(Union::NEVER);
                let skip = self.arm(*test, *yes, &mut result, code)?;
                let last = self.emit(*no, code)?;
                self.join(&mut result, last);
                code[skip] = I::Jump(code.len());
                result
            }
            Expr::Select(arms, fallback) => {
                if arms.is_empty() {
                    return self.emit(*fallback, code);
                }
                let base = self.exits.len();
                let mut result = Bound::Fixed(Union::NEVER);
                for (test, value) in arms {
                    let skip = self.arm(test, value, &mut result, code)?;
                    self.exits.push(skip);
                }
                let last = self.emit(*fallback, code)?;
                self.join(&mut result, last);
                for skip in self.exits.drain(base..) {
                    code[skip] = I::Jump(code.len());
                }
                result
            }
            Expr::Index(span, key) => {
                debug_assert_eq!(span.count, 0);
                let input = self.emit(*key, code)?;
                self.require(input, Union::atom(Base::Int))?;
                code.push(I::Index(span));
                Bound::Fixed(Union::NEVER)
            }
            Expr::Ascribe(ty, x) => {
                let input = self.emit(*x, code)?;
                self.require(input, ty.downward())?;
                if let Some(to) = ty.widening() {
                    code.push(I::Cast(to));
                }
                Bound::Fixed(ty)
            }
            Expr::Display(x) => {
                self.emit(*x, code)?;
                code.push(I::Display);
                Bound::Fixed(Union::atom(Base::Str))
            }
            Expr::Format(spec, x) => {
                let input = self.emit(*x, code)?;
                if spec.integer() {
                    self.require(input, Union::atom(Base::Int))?;
                }
                code.push(I::Format(spec));
                Bound::Fixed(Union::atom(Base::Str))
            }
            Expr::Abort(x) => {
                let msg = self.emit(*x, code)?;
                self.require(msg, Union::atom(Base::Str))?;
                code.push(I::Stop);
                let i = self.results.len();
                if self.stops.last() != Some(&i) {
                    self.stops.push(i);
                }
                // A link directly into a stop is constrained to never.
                let out = self.graph.fresh(Union::NEVER);
                self.graph.require(out, Union::NEVER);
                Bound::Cell(out)
            }
            Expr::Call(..)
            | Expr::Capture(..)
            | Expr::CapturedIndex(..)
            | Expr::Make(..)
            | Expr::Case(..) => unreachable!("independent initializer"),
        })
    }

    fn cell(&mut self, value: Bound) -> usize {
        match value {
            Bound::Fixed(ty) => self.graph.fresh(ty),
            Bound::Cell(i) => i,
        }
    }

    fn require(&mut self, value: Bound, limit: Union) -> Result<(), Error> {
        match value {
            Bound::Fixed(ty) if !ty.subset(limit) => return Err(Error::Inconsistent),
            Bound::Fixed(_) => {}
            Bound::Cell(i) => self.graph.require(i, limit),
        }
        Ok(())
    }

    fn binary(
        &mut self,
        op: Op,
        minimum: Option<Base>,
        a: Expr,
        b: Expr,
        code: &mut Vec<I>,
    ) -> Result<Bound, Error> {
        let left = self.emit(a, code)?;
        let right = self.emit(b, code)?;
        let pc = code.len();
        code.push(I::Op(op));
        let (input, output) = op.types();
        let domain = Union::atom(input).downward();
        if minimum.is_some() || (self.widen && input == Base::Int) {
            if let (Bound::Fixed(a), Bound::Fixed(b)) = (left, right)
                && minimum.is_none()
                && a.join(b).subset(domain)
            {
                return Ok(Bound::Fixed(Union::atom(output)));
            }
            let left = self.cell(left);
            let right = self.cell(right);
            let result = self.graph.fresh(Union::NEVER);
            self.pending.push((
                self.results.len(),
                Precision::new(op, minimum.unwrap_or(Base::Int), left, right, result, pc)?,
            ));
            return Ok(Bound::Cell(result));
        }
        self.require(left, domain)?;
        self.require(right, domain)?;
        Ok(Bound::Fixed(Union::atom(output)))
    }

    fn arm(
        &mut self,
        test: Expr,
        value: Expr,
        result: &mut Bound,
        code: &mut Vec<I>,
    ) -> Result<usize, Error> {
        let test = self.emit(test, code)?;
        self.require(test, Union::atom(Base::Bool))?;
        let guard = code.len();
        code.push(I::JumpUnless(0));
        let value = self.emit(value, code)?;
        self.join(result, value);
        let skip = code.len();
        code.push(I::Jump(0));
        code[guard] = I::JumpUnless(code.len());
        Ok(skip)
    }

    // ClosedInitializers.flat_join. The first open arm creates one
    // destination for all alternatives, including the fallback.
    fn join(&mut self, result: &mut Bound, arm: Bound) {
        match (*result, arm) {
            (Bound::Fixed(a), Bound::Fixed(b)) => *result = Bound::Fixed(a.join(b)),
            (Bound::Cell(dst), Bound::Fixed(ty)) => self.graph.seed(dst, ty),
            (current, Bound::Cell(src)) => {
                let dst = self.cell(current);
                self.graph.transfer(src, dst);
                *result = Bound::Cell(dst);
            }
        }
    }
}

#[cfg(test)]
mod tests;
