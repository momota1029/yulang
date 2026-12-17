//! Finite execution of the addressed machine. Each iteration issues at
//! most one instruction read, independently of the number of walls crossed.
use super::{
    Program, Value, Word,
    control::{self, Command as C},
    data::*,
    shared::Heap,
};
use crate::effect::stack::Stack;

/// The global function table is compiled once. Each invocation prepends
/// its still suspended argument to this same environment.
pub struct Runtime<'p> {
    pub(super) library: &'p [Program],
    pub(super) globals: Env<'p>,
    pub(super) heap: Heap<'p>,
}

impl<'p> Runtime<'p> {
    pub fn new(library: &'p [Program]) -> Self {
        let heap = Heap::default();
        let globals = globals(&heap, library.len(), Env::default());
        Self {
            library,
            globals,
            heap,
        }
    }

    /// Create an unevaluated computation in exactly the supplied environment.
    pub fn job(&self, program: &'p Program, bindings: Vec<Job<'p>>) -> Job<'p> {
        Job(Work::Code(Pc::entry(program), self.bindings(bindings)))
    }

    /// Enter a program with the global functions followed by external bindings.
    pub fn start(&self, program: &'p Program, outer: Vec<Job<'p>>) -> State<'p> {
        let env = self.inputs(outer);
        Job(Work::Code(Pc::entry(program), env)).start()
    }

    pub(super) fn inputs(&self, outer: Vec<Job<'p>>) -> Env<'p> {
        if outer.is_empty() {
            self.globals.clone()
        } else {
            globals(&self.heap, self.library.len(), self.bindings(outer))
        }
    }

    fn bindings(&self, bindings: Vec<Job<'p>>) -> Env<'p> {
        bindings
            .into_iter()
            .rev()
            .fold(Env::default(), |env, x| env.cons(&self.heap, x.0))
    }

    /// Take one pulse, with up to `extra` further pulses while progress continues.
    /// A pause retains the precise state for the next call.
    pub fn drive(&self, state: State<'p>, extra: usize) -> Pulse<'p> {
        self.drive_counted(state, extra).0
    }

    /// Number of fetches from the term, group, and global function tables.
    /// This excludes local environment, stack, field, and control table reads.
    pub fn drive_counted(&self, mut state: State<'p>, mut extra: usize) -> (Pulse<'p>, u128) {
        let mut total = 0;
        loop {
            let (pulse, read) = self.tick(state);
            total += u128::from(read);
            match pulse {
                Pulse::Step(next) if extra != 0 => {
                    state = next;
                    extra -= 1;
                }
                h => return (h, total),
            }
        }
    }

    pub(super) fn frame(&self, x: Work<'p>, p: Plain<'p>) -> Work<'p> {
        Work::Frame(self.heap.share((x, p)))
    }

    fn tick(&self, state: State<'p>) -> (Pulse<'p>, bool) {
        let State {
            mut focus,
            mut stack,
        } = state;
        loop {
            let cmd = control::focus(focus.tag());
            match (cmd, focus) {
                (C::Complete, Work::Value(v)) => return self.finish(v, stack),
                (C::Dispatch, Work::Ask(key, payload)) => {
                    return (self.dispatch(key, payload, stack), false);
                }
                (C::FetchTerm, Work::Eval(a, env)) => {
                    return (
                        Pulse::Step(State {
                            focus: self.enter(a, env),
                            stack,
                        }),
                        true,
                    );
                }
                (C::FetchGroup, Work::Code(pc, env)) => {
                    let focus = self.group(pc, env, &mut stack);
                    return (Pulse::Step(State { focus, stack }), true);
                }
                (C::Unroll, Work::Fix(rhs, env)) => {
                    let inner = env.cons(&self.heap, Work::Fix(rhs, env.clone()));
                    return (
                        Pulse::Step(State {
                            focus: Work::Eval(rhs, inner),
                            stack,
                        }),
                        false,
                    );
                }
                (C::Push, Work::Frame(edge)) => {
                    focus = edge.0.clone();
                    stack.push(Frame::Plain(edge.1.clone()));
                }
                (C::Seal, Work::Seal(edge)) => {
                    focus = edge.0.clone();
                    stack.delimiter(Frame::Wall(edge.1.clone()));
                }
                (C::CheckAbort, Work::Abort(Word::Scalar(Value::Text(t)))) => {
                    return (Pulse::Abort(t), false);
                }
                _ => return (Pulse::Error, false),
            }
        }
    }

    fn group(&self, Pc(code, i): Pc<'p>, env: Env<'p>, stack: &mut Stack<Frame<'p>>) -> Work<'p> {
        let root = Addr::root(&code.entries()[i]);
        match control::group(i > 0) {
            C::Body => Work::Eval(root, env),
            C::Group => {
                stack.push(Frame::Plain(Plain::Group(Pc(code, i - 1), env.clone())));
                Work::Fix(root, env)
            }
            _ => Work::Stuck,
        }
    }
}

fn globals<'p>(heap: &Heap<'p>, size: usize, tail: Env<'p>) -> Env<'p> {
    (0..size).rev().fold(tail, |env, i| {
        env.cons(
            heap,
            Work::Value(Item::external(Word::Scalar(Value::Num(i.into())))),
        )
    })
}
