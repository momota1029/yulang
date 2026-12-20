//! Supply the open declaration with a trace of unit requests. Every
//! dynamic invocation of the arm shares this single block of VM code.
use super::super::super::super::context::{Report, Scalar, Shots};
use crate::fatal::Exit;
use crate::recursive::branch::{
    Binding, Expr, Function, Op, Outcome, Program, Step, Value,
    handlers::{After, Clause, Code, Kind, Op as Control, Send},
};

struct Image {
    cells: Vec<Expr>,
    steps: Vec<Step>,
}

fn literal(n: u64) -> Expr {
    Expr::Literal(Value::Num(n.into()))
}

fn read(i: usize) -> Expr {
    Expr::Read(i + 1)
}

fn binary(op: Op, a: Expr, b: Expr) -> Expr {
    Expr::Binary(op, Box::new(a), Box::new(b))
}

fn expression(s: &Scalar, input: usize) -> Expr {
    match s {
        Scalar::Hole => read(input),
        Scalar::Lit(n) => literal(*n),
        Scalar::Add(a, b) => binary(Op::Add, expression(a, input), expression(b, input)),
        Scalar::Mul(a, b) => binary(Op::Mul, expression(a, input), expression(b, input)),
    }
}

impl Image {
    fn control(&mut self, op: Control) {
        self.steps.push(Step::Handler(Box::new(op)));
    }

    fn cell(&mut self, expr: Expr) -> usize {
        let i = self.cells.len();
        self.cells.push(expr);
        i
    }

    fn eval(&mut self, expr: Expr) -> usize {
        let i = self.cell(expr);
        self.steps.push(Step::Eval(i));
        i
    }

    fn arm(&mut self, e: &Shots, raw: usize, exit: usize) -> usize {
        match e {
            Shots::Add(l, r) => {
                let x = self.arm(l, raw, exit);
                let y = self.arm(r, raw, exit);
                self.eval(binary(Op::Add, read(x), read(y)))
            }
            Shots::Install(n, body) => {
                let answer = self.eval(literal(*n));
                let dest = self.cell(literal(0));
                let pc = self.steps.len();
                self.steps.push(Step::Jump(0));
                let from = self.eval(expression(body, raw));
                self.steps.push(Step::Set { to: raw, from });
                self.steps.push(Step::Jump(exit));
                self.steps[pc] = Step::Handler(Box::new(Control::Resume {
                    owner: 0,
                    source: None,
                    between: [].into(),
                    hidden: [].into(),
                    answer: Some(answer),
                    dest: Some(dest),
                    wrap: true,
                    after: Some(After::new(self.steps.len())),
                    args: Box::new([]),
                }));
                dest
            }
        }
    }

    fn new(report: &Report, count: u64) -> (Self, usize, usize) {
        let mut image = Self {
            steps: vec![Step::Jump(0)],
            cells: vec![],
        };
        // One request site and a fixed register range for any count.
        let raw = image.eval(literal(0));
        let remaining = image.eval(literal(count));
        let start = image.steps.len();
        let test = image.eval(binary(Op::Greater, read(remaining), literal(0)));
        let stop = image.steps.len();
        image.steps.push(Step::Jump(0));
        let reply = image.cell(literal(0));
        image.control(Control::Perform(Send {
            evidence: None,
            #[cfg(test)]
            origin: None,
            installations: [].into(),
            protected: [].into(),
            operation: 0,
            host: None,
            payload: None,
            reply: Some(reply),
            hidden: [].into(),
        }));
        let sum = image.eval(binary(Op::Add, read(raw), read(reply)));
        image.steps.push(Step::Set { to: raw, from: sum });
        let dec = image.eval(binary(Op::Sub, read(remaining), literal(1)));
        image.steps.push(Step::Set {
            to: remaining,
            from: dec,
        });
        image.steps.push(Step::Jump(start));
        let body_end = image.cells.len();
        let exit = image.steps.len();
        image.steps[stop] = Step::Unless { test, target: exit };
        image.control(Control::Yield(0));
        let value = image.eval(expression(&report.value, raw));
        image.control(Control::Finish {
            owner: 0,
            result: Some(value),
        });
        let entry = image.steps.len();
        let result = image.arm(&report.expr, raw, exit);
        image.control(Control::Finish {
            owner: 0,
            result: Some(result),
        });
        let out = image.cell(literal(0));
        let limit = image.cells.len();
        image.steps[0] = Step::Handler(Box::new(Control::Enter(Code {
            first: 0,
            body_end,
            limit,
            extent: limit,
            value: Some(raw),
            out: Some(out),
            after: image.steps.len(),
            collect: None,
            snapshot: true,
            initial: Box::new([]),
            clauses: vec![Clause {
                operation: 0,
                payload: None,
                entry,
            }],
        })));
        let root = image.eval(read(out));
        (image, root, value)
    }
}

pub(super) fn compile(report: &Report, count: u64) -> (Program, Vec<Step>, usize, usize) {
    let (Image { cells, mut steps }, root, value) = Image::new(report, count);
    let slots = (0..cells.len()).map(Binding::Value).collect::<Vec<_>>();
    let code = Program::module(
        vec![Function {
            bindings: cells,
            body: literal(0),
        }],
        &slots,
    )
    .unwrap();
    assert!(code.check_steps(&mut steps, |_| Kind::Scalar));
    (code, steps, root, value)
}

pub(super) fn run(report: &Report, count: u64) -> (u64, Vec<u64>) {
    let (code, steps, root, value) = compile(report, count);
    let mut arms = Vec::new();
    let mut values = Vec::new();
    let result = code.run_script(
        &steps,
        32,
        None,
        None,
        |_, _| None,
        |slot, v| {
            if slot == Some(root) || slot == Some(value) {
                let Value::Num(n) = v else {
                    panic!("integer result required")
                };
                let output = if slot == Some(root) {
                    &mut values
                } else {
                    &mut arms
                };
                output.push(u64::try_from(n).unwrap());
            }
            Some(())
        },
    );
    assert_eq!(
        result,
        Some(Exit::Return(Outcome::Value(Value::Bit(false))))
    );
    let [v] = values.as_slice() else {
        panic!("expected one root")
    };
    (*v, arms)
}

#[test]
fn context_boundaries_are_checked_before_execution() {
    let report = Report {
        target: (0, 0),
        keys: vec![(0, 0)],
        allowed: vec![0],
        graph: "".into(),
        value: Scalar::Hole,
        expr: Shots::Install(1, Scalar::Hole),
    };
    let (code, steps, _, _) = compile(&report, 1);
    let (deep, more, _, _) = compile(&report, 32768);
    assert_eq!(code.initializer_count(), deep.initializer_count());
    assert_eq!(steps.len(), more.len());
    let pc = steps
        .iter()
        .position(|s| {
            matches!(s, Step::Handler(op)
        if matches!(op.as_ref(), Control::Resume { after: Some(_), .. }))
        })
        .unwrap();
    let invalid = |at: usize, step| {
        let mut bad = steps.clone();
        bad[at] = step;
        assert!(!code.check_steps(&mut bad, |_| Kind::Scalar));
    };
    invalid(pc + 1, Step::Handler(Box::new(Control::Pass(0))));
    invalid(pc + 1, Step::Eval(0));
    invalid(pc + 2, Step::Set { to: 1, from: 0 });
    invalid(pc + 3, Step::Jump(pc));
    let Step::Handler(op) = &steps[pc] else {
        unreachable!()
    };
    let mut bare = op.clone();
    let Control::Resume { wrap, .. } = bare.as_mut() else {
        unreachable!()
    };
    *wrap = false;
    invalid(pc, Step::Handler(bare));
    assert_eq!(run(&report, 32768), (32768, vec![32768]));
}
