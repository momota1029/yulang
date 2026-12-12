//! Resumable search with a single observable step. Only search operations
//! are consumed here. Foreign requests suspend the entire pending search.
use super::{Instr, Mark, Outcome, Request, Value, arm::Runner, chain::Chain};
use std::rc::Rc;

pub enum Split<'a, A> {
    End,
    Yield(A, Logic<'a, A>),
    Request {
        mark: &'a Mark,
        payload: bool,
        resume: Rc<dyn Fn(u64) -> Logic<'a, A> + 'a>,
    },
    Timeout,
    Stuck,
}

enum Step<'a, A> {
    Return(Split<'a, A>),
    Next(Logic<'a, A>),
}

/// Reusable, delayed computation. Calling msplit twice on the *same*
/// computation replays it. To continue, split the returned tail instead.
pub struct Logic<'a, A>(Rc<dyn Fn() -> Step<'a, A> + 'a>);

impl<A> Clone for Logic<'_, A> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

type Branch<'a, A, B> = Rc<dyn Fn(A) -> Logic<'a, B> + 'a>;

impl<'a, A: 'a> Logic<'a, A> {
    pub fn delay(f: impl Fn() -> Split<'a, A> + 'a) -> Self {
        Self(Rc::new(move || Step::Return(f())))
    }

    pub fn empty() -> Self {
        Self::delay(|| Split::End)
    }

    pub fn pure(x: A) -> Self
    where
        A: Clone,
    {
        Self::delay(move || Split::Yield(x.clone(), Self::empty()))
    }

    pub fn msplit(&self) -> Split<'a, A> {
        let mut step = self.0();
        loop {
            match step {
                Step::Return(answer) => return answer,
                Step::Next(rest) => step = rest.0(),
            }
        }
    }

    pub fn append(self, other: Self) -> Self {
        self.merge(other, false)
    }

    pub fn interleave(self, other: Self) -> Self {
        self.merge(other, true)
    }

    fn merge(self, other: Self, fair: bool) -> Self {
        Self(Rc::new(move || match self.msplit() {
            Split::End => Step::Next(other.clone()),
            Split::Yield(x, tail) => Step::Return(Split::Yield(
                x,
                if fair {
                    other.clone().interleave(tail)
                } else {
                    tail.append(other.clone())
                },
            )),
            Split::Request {
                mark,
                payload,
                resume,
            } => {
                let other = other.clone();
                Step::Return(Split::Request {
                    mark,
                    payload,
                    resume: Rc::new(move |i| resume(i).merge(other.clone(), fair)),
                })
            }
            Split::Stuck => Step::Return(Split::Stuck),
            Split::Timeout => Step::Return(Split::Timeout),
        }))
    }

    pub fn once(self) -> Self {
        Self::delay(move || match self.msplit() {
            Split::Yield(x, _) => Split::Yield(x, Self::empty()),
            Split::Request {
                mark,
                payload,
                resume,
            } => Split::Request {
                mark,
                payload,
                resume: Rc::new(move |i| resume(i).once()),
            },
            other => other,
        })
    }

    pub fn bind<B: 'a>(self, f: impl Fn(A) -> Logic<'a, B> + 'a) -> Logic<'a, B> {
        self.then(Rc::new(f), Logic::empty(), false)
    }

    pub fn fair_bind<B: 'a>(self, f: impl Fn(A) -> Logic<'a, B> + 'a) -> Logic<'a, B> {
        self.then(Rc::new(f), Logic::empty(), true)
    }

    /// Soft cut. Once the test has succeeded, failure in the yes branch
    /// cannot select no. Subsequent test answers are still available.
    pub fn ifte<B: 'a>(
        self,
        yes: impl Fn(A) -> Logic<'a, B> + 'a,
        no: Logic<'a, B>,
    ) -> Logic<'a, B> {
        self.then(Rc::new(yes), no, false)
    }

    fn then<B: 'a>(self, yes: Branch<'a, A, B>, no: Logic<'a, B>, fair: bool) -> Logic<'a, B> {
        Logic(Rc::new(move || match self.msplit() {
            Split::End => Step::Next(no.clone()),
            Split::Yield(x, tail) => {
                let rest = tail.then(yes.clone(), Logic::empty(), fair);
                Step::Next(yes(x).merge(rest, fair))
            }
            Split::Request {
                mark,
                payload,
                resume,
            } => {
                let (yes, no) = (yes.clone(), no.clone());
                Step::Return(Split::Request {
                    mark,
                    payload,
                    resume: Rc::new(move |i| resume(i).then(yes.clone(), no.clone(), fair)),
                })
            }
            Split::Timeout => Step::Return(Split::Timeout),
            Split::Stuck => Step::Return(Split::Stuck),
        }))
    }
}

pub struct Search {
    pick: Mark,
    reject: Mark,
}

impl Search {
    pub fn new(pick: Mark, reject: Mark) -> Option<Self> {
        (pick != reject).then_some(Self { pick, reject })
    }

    pub fn start<'a>(&'a self, code: &'a Instr, runner: &'a Runner<'_>) -> Logic<'a, Value> {
        Frontier {
            search: self,
            runner,
        }
        .pending(Chain::default().cons(Job::Start(code)))
    }
}

enum Job<'a> {
    Start(&'a Instr),
    Resume(Request<'a>, bool, u64),
}

#[derive(Clone, Copy)]
struct Frontier<'a> {
    search: &'a Search,
    runner: &'a Runner<'a>,
}

impl<'a> Frontier<'a> {
    fn pending(self, jobs: Chain<Job<'a>>) -> Logic<'a, Value> {
        Logic::delay(move || self.run(jobs.clone()))
    }

    fn run(self, mut jobs: Chain<Job<'a>>) -> Split<'a, Value> {
        let fuel = self.runner.fuel;
        while let Some((job, rest)) = jobs.uncons() {
            let (mut active, mut outcome) = match job {
                Job::Start(code) => (true, code.run(fuel)),
                Job::Resume(q, a, i) => (*a, q.resume(*i, fuel)),
            };
            jobs = rest;
            loop {
                (active, outcome) = self.runner.react(active, outcome);
                match outcome {
                    Outcome::Returned(x) => return Split::Yield(x, self.pending(jobs)),
                    Outcome::Stuck => return Split::Stuck,
                    Outcome::Timeout => return Split::Timeout,
                    Outcome::Suspended(q) if *q.mark == self.search.pick => {
                        // The right sibling is data. Do not run it until demanded.
                        jobs = jobs.cons(Job::Resume(q.clone(), active, 1));
                        outcome = q.resume(0, fuel);
                    }
                    Outcome::Suspended(q) if *q.mark == self.search.reject => break,
                    Outcome::Suspended(q) => {
                        return Split::Request {
                            mark: q.mark,
                            payload: q.payload,
                            resume: Rc::new(move |i| {
                                self.pending(jobs.cons(Job::Resume(q.clone(), active, i)))
                            }),
                        };
                    }
                }
            }
        }
        Split::End
    }
}
