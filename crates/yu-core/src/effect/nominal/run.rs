use super::{Body, Code, Program};
use crate::effect::{
    Interaction, Mark, Outcome, Request, Value,
    call::{Closure, Creation, Forward},
};

pub type ResultStep<'p> = Interaction<Pause<'p>>;

impl Program {
    /// Independent fuel for each VM entry, as in Nominal.observe.
    pub fn run(&self, fuel: usize) -> ResultStep<'_> {
        drive(Step::Start(self, 0), fuel)
    }
}

#[derive(Clone)]
pub struct Pause<'p>(Saved<'p>);

#[derive(Clone)]
enum Saved<'p> {
    Work(Request<'p>, Mode<'p>),
    Make(Forward<'p>, &'p Body),
}

#[derive(Clone)]
enum Mode<'p> {
    Test(&'p Program, usize, usize),
    Data(&'p Body),
    Arg(Closure<'p>),
    Finish,
}

impl<'p> Pause<'p> {
    pub fn mark(&self) -> &'p Mark {
        match &self.0 {
            Saved::Work(q, _) => q.mark,
            Saved::Make(q, _) => q.mark(),
        }
    }

    pub fn payload(&self) -> bool {
        match &self.0 {
            Saved::Work(q, _) => q.payload,
            Saved::Make(q, _) => q.payload(),
        }
    }

    pub fn resume(&self, reply: u64, fuel: usize) -> ResultStep<'p> {
        drive(
            match &self.0 {
                Saved::Work(q, m) => Step::Work(q.resume(reply, fuel), m.clone()),
                Saved::Make(q, arm) => Step::Make(q.resume(reply, fuel), arm),
            },
            fuel,
        )
    }
}

enum Step<'p> {
    Start(&'p Program, usize),
    Work(Outcome<'p>, Mode<'p>),
    Make(Creation<'p>, &'p Body),
}

fn drive<'p>(mut step: Step<'p>, fuel: usize) -> ResultStep<'p> {
    loop {
        step = match step {
            Step::Start(p, pc) => match &p.code[pc] {
                Code::Test(test, no) => Step::Work(test.run(fuel), Mode::Test(p, pc + 1, *no)),
                Code::Null(i) => {
                    let Body::Ignore(x) = &p.arms[*i] else {
                        return ResultStep::Stuck;
                    };
                    Step::Work(x.run(fuel), Mode::Finish)
                }
                Code::Data(x, i) => Step::Work(x.run(fuel), Mode::Data(&p.arms[*i])),
                Code::Fn(f, i) => Step::Make(f.create(fuel), &p.arms[*i]),
            },
            Step::Work(Outcome::Returned(v), mode) => match mode {
                Mode::Test(p, yes, no) => {
                    let Value::Bit(b) = v else {
                        return ResultStep::Stuck;
                    };
                    Step::Start(p, if b { yes } else { no })
                }
                Mode::Data(Body::Read(x)) => Step::Work(x.local(v, fuel), Mode::Finish),
                Mode::Data(Body::Ignore(x)) => Step::Work(x.run(fuel), Mode::Finish),
                Mode::Data(Body::Call(_)) => return ResultStep::Stuck,
                Mode::Arg(c) => Step::Work(c.invoke(v, fuel), Mode::Finish),
                Mode::Finish => return ResultStep::Returned(v),
            },
            Step::Work(Outcome::Suspended(q), m) => {
                return ResultStep::Suspended(Pause(Saved::Work(q, m)));
            }
            Step::Make(Creation::Forward(q), arm) => {
                return ResultStep::Suspended(Pause(Saved::Make(q, arm)));
            }
            Step::Make(Creation::Ready(c), arm) => match arm {
                Body::Ignore(x) => Step::Work(x.run(fuel), Mode::Finish),
                Body::Call(arg) => Step::Work(arg.run(fuel), Mode::Arg(c)),
                Body::Read(_) => return ResultStep::Stuck,
            },
            Step::Make(Creation::Stuck, _) | Step::Work(Outcome::Stuck, _) => {
                return ResultStep::Stuck;
            }
            Step::Make(Creation::Timeout, _) | Step::Work(Outcome::Timeout, _) => {
                return ResultStep::Timeout;
            }
        };
    }
}
