//! Instruction dispatch for the handler fragment. Fuel is counted in
//! logical machine steps even when a single window skips many frames.

use super::chain::Chain;
use super::stack::{Saved, Stack};
use super::{Arm, Instr, Mark, Value};
use std::sync::Arc;

#[derive(Debug)]
pub enum Outcome<'p> {
    Returned(Value),
    Suspended(Request<'p>),
    Stuck,
    Timeout,
}

#[derive(Clone)]
pub struct Request<'p> {
    pub mark: &'p Mark,
    pub payload: bool,
    saved: Saved<Frame<'p>>,
}

impl std::fmt::Debug for Request<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Request")
            .field("mark", self.mark)
            .field("payload", &self.payload)
            .finish_non_exhaustive()
    }
}

impl Instr {
    pub(super) fn enter<'p>(
        &'p self,
        captured: &Value,
        request: Option<&Request<'p>>,
        argument: Value,
        fuel: usize,
    ) -> Outcome<'p> {
        let mut env = Env::default().put(captured.clone()).put(argument);
        if let Some(q) = request {
            env.slots = env.slots.cons(q.saved.clone());
        }
        drive(Control::Eval(self, env), Stack::default(), fuel)
    }
    pub(super) fn local(&self, value: Value, fuel: usize) -> Outcome<'_> {
        drive(
            Control::Eval(self, Env::default().put(value)),
            Stack::default(),
            fuel,
        )
    }
    pub fn run(&self, fuel: usize) -> Outcome<'_> {
        drive(Control::Eval(self, Env::default()), Stack::default(), fuel)
    }
}

impl<'p> Request<'p> {
    pub fn resume(&self, reply: u64, fuel: usize) -> Outcome<'p> {
        let mut stack = Stack::default();
        stack.restore(&self.saved);
        drive(Control::Ret(Some(Value::Int(reply))), stack, fuel)
    }

    pub fn windows(&self) -> usize {
        self.saved.iter().count()
    }
}

#[derive(Clone, Default)]
struct Env<'p> {
    vars: Chain<Value>,
    slots: Chain<Saved<Frame<'p>>>,
}

impl<'p> Env<'p> {
    fn resume(&self, slot: usize, value: u64, stack: &mut Stack<Frame<'p>>) -> Control<'p> {
        let Some(k) = self.slots.iter().nth(slot) else {
            return Control::Ret(None);
        };
        stack.restore(k);
        Control::Ret(Some(Value::Int(value)))
    }
    fn put(&self, x: Value) -> Self {
        Self {
            vars: self.vars.cons(x),
            slots: self.slots.clone(),
        }
    }
}

#[derive(Clone)]
enum Subject<'p> {
    Value(Value),
    Operation(Request<'p>),
}

enum Control<'p> {
    Eval(&'p Instr, Env<'p>),
    Ret(Option<Value>),
    Ask(Request<'p>),
    Scan(&'p [Arm], Subject<'p>, Env<'p>),
}

#[derive(Clone)]
enum Frame<'p> {
    Seq(&'p Instr, Env<'p>),
    Tag(&'p Arc<str>),
    Zero,
    Cases(&'p [Arm], Env<'p>),
    Handler(&'p [Arm], &'p [Arm], Env<'p>),
    Check(&'p Instr, Value, &'p [Arm], Subject<'p>, Env<'p>),
}

fn drive<'p>(mut cmd: Control<'p>, mut stack: Stack<Frame<'p>>, mut fuel: usize) -> Outcome<'p> {
    use Control::*;
    while fuel > 0 {
        fuel -= 1;
        cmd = match cmd {
            Eval(e, env) => eval(e, env, &mut stack),
            Ret(v) => match stack.pop() {
                Some(f) => f.returned(v),
                None => return v.map_or(Outcome::Stuck, Outcome::Returned),
            },
            Scan(arms, subject, env) => scan(arms, subject, env, &mut stack),
            Ask(mut q) => {
                let Some(w) = stack.cut() else {
                    return Outcome::Suspended(q);
                };
                let Some(left) = fuel.checked_sub(w.len() - 1) else {
                    return Outcome::Timeout;
                };
                fuel = left;
                // A delimiter can only be at the bottom. All skipped
                // frames stay in the resumption in their original order.
                if let Frame::Handler(ops, _, env) = w.first() {
                    let ops = *ops;
                    let local = Env {
                        vars: env.vars.clone(),
                        slots: env.slots.cons(w.inside(&q.saved)),
                    };
                    q.saved = q.saved.cons(w);
                    Scan(ops, Subject::Operation(q), local)
                } else {
                    q.saved = q.saved.cons(w);
                    Ask(q)
                }
            }
        }
    }
    Outcome::Timeout
}

fn eval<'p>(e: &'p Instr, env: Env<'p>, stack: &mut Stack<Frame<'p>>) -> Control<'p> {
    use Control::*;
    match e {
        Instr::Lit(x) => Ret(Some(x.clone())),
        Instr::Read(i) => Ret(env.vars.iter().nth(*i).cloned()),
        Instr::Seq(x, y) => {
            stack.push(Frame::Seq(y, env.clone()));
            Eval(x, env)
        }
        Instr::Tag(k, x) => {
            stack.push(Frame::Tag(k));
            Eval(x, env)
        }
        Instr::Zero(x) => {
            stack.push(Frame::Zero);
            Eval(x, env)
        }
        Instr::Send(mark, b) => Ask(Request {
            mark,
            payload: *b,
            saved: Saved::default(),
        }),
        Instr::Resume(i, v) => env.resume(*i, *v, stack),
        Instr::ResumeVar(i, j) => match env.vars.iter().nth(*j) {
            Some(Value::Int(v)) => env.resume(*i, *v, stack),
            _ => Ret(None),
        },
        Instr::Cases(x, arms) => {
            stack.push(Frame::Cases(arms, env.clone()));
            Eval(x, env)
        }
        Instr::Install(x, ops, values) => {
            stack.delimiter(Frame::Handler(ops, values, env.clone()));
            Eval(x, env)
        }
    }
}

impl<'p> Frame<'p> {
    fn returned(self, v: Option<Value>) -> Control<'p> {
        use Control::*;
        let Some(x) = v else { return Ret(None) };
        match self {
            Self::Seq(body, env) => Eval(body, env.put(x)),
            Self::Tag(k) => Ret(Some(Value::Tag(k.clone(), Arc::new(x)))),
            Self::Zero => match x {
                Value::Int(i) => Ret(Some(Value::Bit(i == 0))),
                _ => Ret(None),
            },
            Self::Handler(_, [], _) => Ret(Some(x)),
            Self::Handler(_, arms, env) | Self::Cases(arms, env) => {
                Scan(arms, Subject::Value(x), env)
            }
            Self::Check(body, bound, tail, subj, env) => match x {
                Value::Bit(true) => Eval(body, env.put(bound)),
                Value::Bit(false) => Scan(tail, subj, env),
                _ => Ret(None),
            },
        }
    }
}

fn scan<'p>(
    arms: &'p [Arm],
    subject: Subject<'p>,
    env: Env<'p>,
    stack: &mut Stack<Frame<'p>>,
) -> Control<'p> {
    use Control::*;
    let Some((a, tail)) = arms.split_first() else {
        return match subject {
            Subject::Value(_) => Ret(None),
            Subject::Operation(q) => Ask(q),
        };
    };
    let (key, x) = match &subject {
        Subject::Value(v) => (None, v),
        Subject::Operation(q) => (Some(q.mark), &Value::Bit(q.payload)),
    };
    if key != a.target.as_ref() {
        return Scan(tail, subject, env);
    }
    let Some(bound) = a.pattern.pick(x).cloned() else {
        return Scan(tail, subject, env);
    };
    if let Some(test) = &a.guard {
        let local = env.put(bound.clone());
        stack.push(Frame::Check(&a.body, bound, tail, subject, env));
        Eval(test, local)
    } else {
        Eval(&a.body, env.put(bound))
    }
}
