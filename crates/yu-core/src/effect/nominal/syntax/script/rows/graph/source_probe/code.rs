//! Emit the strict expression in two forms. The tree is the input to
//! inference. The instruction report reads back the immutable program.
use crate::effect::bytecode::{Key, Op, Program, Term, Word};
use crate::recursive::branch::Value;

pub(super) enum Expr {
    Lit(Word),
    Var(usize),
    Request(Key, Box<Self>),
    Branch(Box<Self>, Box<Self>, Box<Self>),
}

fn literal(w: &Word) -> String {
    match w {
        Word::Unit => ".lit .unit".into(),
        Word::Scalar(Value::Num(i)) => format!(".lit (.int {i})"),
        Word::Scalar(Value::Bit(b)) => format!(".lit (.bool {b})"),
        Word::Scalar(Value::Float(bits)) => {
            format!(".lit (.float (Yulang.Binary64.ofWord {bits}))")
        }
        Word::Scalar(Value::Text(t)) => {
            // Decimal Unicode scalars cannot inject Lean source text.
            let chars = t.chars().map(u32::from).collect::<Vec<_>>();
            format!(".lit (.str (String.ofList ({chars:?}.map Char.ofNat)))")
        }
        Word::Scalar(Value::Rat(_)) => panic!("not a literal in the strict expression reader"),
    }
}

impl Expr {
    pub(super) fn tree(&self) -> String {
        match self {
            Self::Lit(w) => literal(w),
            Self::Var(i) => format!(".var {i}"),
            Self::Request(key, x) => format!(".ask {key:?} ({})", x.tree()),
            Self::Branch(c, x, y) => {
                format!(".branch ({}) ({}) ({})", c.tree(), x.tree(), y.tree())
            }
        }
    }

    fn append(self, cells: &mut Vec<Op>) -> usize {
        let op = match self {
            Self::Lit(w) => Op::Lit(w),
            Self::Var(i) => Op::Var(i),
            Self::Request(key, x) => Op::Request(key, x.append(cells)),
            Self::Branch(c, x, y) => Op::Branch(c.append(cells), x.append(cells), y.append(cells)),
        };
        let root = cells.len();
        cells.push(op);
        root
    }

    pub(super) fn program(self) -> Program {
        let mut cells = Vec::new();
        let root = self.append(&mut cells);
        assert_eq!(root + 1, cells.len());
        Program::new(Term::new(cells).unwrap())
    }
}

fn body(program: &Program) -> &[Op] {
    let [term] = program.entries() else {
        panic!("expected exactly one final body")
    };
    term.cells()
}

pub(super) fn instructions(program: &Program) -> String {
    body(program)
        .iter()
        .map(|op| match op {
            Op::Lit(w) => literal(w),
            Op::Var(i) => format!(".var {i}"),
            Op::Request(k, i) => format!(".request {k:?} {i}"),
            Op::Branch(c, x, y) => format!(".branch {c} {x} {y}"),
            _ => panic!("unexpected instruction {op:?}"),
        })
        .collect::<Vec<_>>()
        .join(",")
}

// Each change still passes the low-level backward-edge check. The
// source correspondence must reject it, including same-tag changes.
pub(super) fn alterations(program: &Program, i: usize, proof: &mut String) {
    let mut test = |mutate: fn(&mut Vec<Op>)| {
        let mut cells = body(program).to_vec();
        mutate(&mut cells);
        assert_ne!(cells, body(program));
        let altered = Program::new(Term::new(cells).unwrap());
        proof.push_str(&format!(
            "example : ¬ r{i}.checkCode [{}] := by decide +kernel\n",
            instructions(&altered)
        ));
    };
    match i {
        0 => {
            test(|cells| cells[0] = Op::Var(2));
            test(|cells| cells[3] = Op::Branch(0, 2, 1));
            test(|cells| cells[3] = Op::Branch(0, 1, 1));
            test(|cells| cells.push(Op::Var(0)));
        }
        1 => {
            test(|cells| cells[1] = Op::Lit(Word::Scalar(Value::Num(2.into()))));
            test(|cells| {
                let Op::Lit(Word::Scalar(Value::Float(bits))) = &mut cells[2] else {
                    panic!()
                };
                *bits ^= 1;
            });
        }
        6 => {
            test(|cells| cells[0] = Op::Lit(Word::Scalar(Value::Bit(false))));
            test(|cells| {
                let Op::Request((_, op), _) = cells.last_mut().unwrap() else {
                    panic!()
                };
                *op ^= 1;
            });
            test(|cells| {
                let Op::Request(_, arg) = cells.last_mut().unwrap() else {
                    panic!()
                };
                *arg = 1;
            });
        }
        10 => test(|cells| {
            let text = cells
                .iter_mut()
                .find(|o| matches!(o, Op::Lit(Word::Scalar(Value::Text(_)))))
                .unwrap();
            *text = Op::Lit(Word::Scalar(Value::Text("no".into())));
        }),
        _ => (),
    }
}
