//! Ordered scalar IR for a single row. A load can only name a checked
//! column or a literal. There are no calls, writes, jumps or handlers.
//! See Yulang.RowExpression.emit_eq and evaluate_eq.
use super::{Arithmetic, Base, Check, I, Op, Step, Value, lists::sum::Column};
use num_bigint::BigInt;

#[derive(Clone)]
pub(super) struct Expr<T> {
    pub(super) code: Box<[Instruction<T>]>,
    depth: usize,
}

#[derive(Clone, Copy)]
pub(super) enum Instruction<T> {
    Load(usize),
    Literal(T),
    Apply(Binary),
}

#[derive(Clone, Copy)]
pub(super) enum Binary {
    Add,
    Sub,
    Mul,
}

pub(super) trait Element: Copy {
    const BASE: Base;
    fn literal(v: &Value) -> Option<Self>;
    fn column(col: Column<'_>) -> Option<&[Self]>;
    fn apply(op: Binary, x: Self, y: Self) -> Option<Self>;
}

impl<T: Element> Expr<T> {
    // Undo the VM's temporary bindings in reverse evaluation order.
    // A temporary is consumed exactly once, at the top of the pending
    // stack. Refuse shared subgraphs instead of duplicating their work.
    pub(super) fn lower(
        check: &Check<'_>,
        mut steps: &[Step],
        result: &[I],
        column: impl Fn(usize) -> Option<usize>,
    ) -> Option<Self> {
        let mut todo = result.iter().collect::<Vec<_>>();
        let mut code = Vec::new();
        while let Some(i) = todo.pop() {
            code.push(match i {
                I::Capture(slot) if matches!(steps.last(), Some(Step::Eval(i)) if i == slot) => {
                    if !(check.private)(*slot) || !check.typed(*slot, T::BASE) {
                        return None;
                    }
                    let [body @ .., I::Return] = check.code(*slot)? else {
                        return None;
                    };
                    steps = &steps[..steps.len() - 1];
                    todo.extend(body);
                    continue;
                }
                I::Capture(slot) => Instruction::Load(column(*slot)?),
                I::Push(v) => Instruction::Literal(T::literal(v)?),
                I::Op(op) => Instruction::Apply(match (T::BASE, op) {
                    (Base::Int, Op::Add) | (Base::Float, Op::Real(Arithmetic::Add)) => Binary::Add,
                    (Base::Int, Op::Sub) | (Base::Float, Op::Real(Arithmetic::Sub)) => Binary::Sub,
                    (Base::Int, Op::Mul) | (Base::Float, Op::Real(Arithmetic::Mul)) => Binary::Mul,
                    _ => return None,
                }),
                _ => return None,
            });
        }
        if !steps.is_empty() {
            return None;
        }
        code.reverse();
        let (mut depth, mut height) = (0, 0);
        for i in &code {
            match i {
                Instruction::Apply(_) if height < 2 => return None,
                Instruction::Apply(_) => height -= 1,
                _ => height += 1,
            }
            depth = depth.max(height);
        }
        (height == 1).then(|| Self {
            code: code.into(),
            depth,
        })
    }

    pub(super) fn bind<'a>(&'a self, columns: &[Column<'a>]) -> Option<Bound<'a, T>> {
        for instr in &self.code {
            if let Instruction::Load(i) = instr {
                T::column(*columns.get(*i)?)?;
            }
        }
        Some(Bound {
            expr: self,
            stack: Vec::with_capacity(self.depth),
        })
    }
}

pub(super) struct Bound<'a, T> {
    expr: &'a Expr<T>,
    stack: Vec<T>,
}

impl<T: Element> Bound<'_, T> {
    pub(super) fn eval(&mut self, row: usize, columns: &[Column<'_>]) -> Option<T> {
        self.expr
            .run(row, columns, &mut self.stack, |x| x, T::apply)
    }
}

impl Bound<'_, i64> {
    // The slow path borrows the same immutable inputs and has its own
    // scratch space. Never replay a previous addition or a branch.
    pub(super) fn wide(
        &self,
        row: usize,
        columns: &[Column<'_>],
        stack: &mut Vec<BigInt>,
    ) -> Option<BigInt> {
        self.expr
            .run(row, columns, stack, BigInt::from, |op, x, y| {
                Some(match op {
                    Binary::Add => x + y,
                    Binary::Sub => x - y,
                    Binary::Mul => x * y,
                })
            })
    }
}

impl<T: Element> Expr<T> {
    fn run<A>(
        &self,
        row: usize,
        columns: &[Column<'_>],
        stack: &mut Vec<A>,
        convert: impl Fn(T) -> A,
        apply: impl Fn(Binary, A, A) -> Option<A>,
    ) -> Option<A> {
        stack.clear();
        for &i in &self.code {
            let x = match i {
                Instruction::Load(c) => convert(T::column(columns[c])?[row]),
                Instruction::Literal(n) => convert(n),
                Instruction::Apply(op) => {
                    let y = stack.pop()?;
                    let x = stack.pop()?;
                    apply(op, x, y)?
                }
            };
            stack.push(x);
        }
        stack.pop()
    }
}

impl Element for i64 {
    const BASE: Base = Base::Int;
    fn literal(v: &Value) -> Option<Self> {
        let Value::Num(x) = v else { return None };
        i64::try_from(x).ok()
    }
    fn column(col: Column<'_>) -> Option<&[Self]> {
        let Column::Int(xs) = col else { return None };
        Some(xs)
    }
    fn apply(op: Binary, x: Self, y: Self) -> Option<Self> {
        match op {
            Binary::Add => x.checked_add(y),
            Binary::Sub => x.checked_sub(y),
            Binary::Mul => x.checked_mul(y),
        }
    }
}

impl Element for f64 {
    const BASE: Base = Base::Float;
    fn literal(v: &Value) -> Option<Self> {
        let Value::Float(x) = v else { return None };
        Some(f64::from_bits(*x))
    }
    fn column(col: Column<'_>) -> Option<&[Self]> {
        let Column::Float(xs) = col else { return None };
        Some(xs)
    }
    fn apply(op: Binary, x: Self, y: Self) -> Option<Self> {
        let z = match op {
            Binary::Add => x + y,
            Binary::Sub => x - y,
            Binary::Mul => x * y,
        };
        Some(if z.is_nan() { f64::NAN } else { z })
    }
}

#[cfg(all(test, feature = "jit", target_pointer_width = "64"))]
impl Expr<i64> {
    pub(super) fn test(code: Vec<Instruction<i64>>) -> Self {
        Self {
            depth: code.len(),
            code: code.into(),
        }
    }
}
