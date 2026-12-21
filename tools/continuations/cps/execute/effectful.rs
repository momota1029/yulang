//! Borrow pending instructions until an actual send. Only a suspension
//! materializes return frames. No saved frame carries the caller's route.
use super::{
    Action, Code, Context, Frame, Job, Stats, Stop, V,
    scalar::{Fault, Scalar},
};
use crate::{
    Primitive,
    elide::known::{Node, Operand},
    route::Route,
};

#[derive(Clone, Copy)]
pub(crate) struct Return {
    pc: usize,
    right: bool,
    // Pending plain frames below this one in the same invocation.
    depth: u8,
}

pub(super) struct Region<'a, 'b> {
    code: &'a Code<'a>,
    ctx: &'a mut Context<'b>,
    stats: &'a mut Stats,
    fuel: &'a mut usize,
}

impl<'a, 'b> Region<'a, 'b> {
    pub(super) fn new(
        code: &'a Code<'a>,
        ctx: &'a mut Context<'b>,
        stats: &'a mut Stats,
        fuel: &'a mut usize,
    ) -> Self {
        Self {
            code,
            ctx,
            stats,
            fuel,
        }
    }

    pub(super) fn enter(mut self, body: Operand, param: V, route: Route) -> Result<Job, Stop> {
        let arg = Scalar::pack(param).ok_or(Stop::Stuck)?;
        let result = self.eval(body, &arg, &Pending::Base(0));
        self.finish(result, route)
    }

    pub(super) fn resume(
        mut self,
        mut ret: Return,
        mut saved: Scalar,
        answer: V,
    ) -> Result<Job, Stop> {
        let mut answer = Scalar::pack(answer).ok_or(Stop::Stuck)?;
        loop {
            let base = Pending::Base(ret.depth);
            let result = match self.code.known.nodes[ret.pc] {
                Node::Binary(op, _, _) if ret.right => Ok(Scalar::binary(op, saved, answer)?),
                Node::Binary(op, _, right) => self.right(ret.pc, op, right, &saved, answer, &base),
                Node::Branch(_, yes, no) => self.eval(
                    if matches!(answer, Scalar::Bit(true)) {
                        yes
                    } else {
                        no
                    },
                    &saved,
                    &base,
                ),
                Node::Call { body, .. } => self.eval(body, &answer, &base),
                Node::Send { join, .. } => self.suspend(join, answer, &base),
                Node::Enter(_) => unreachable!("tail transfer has no return frame"),
            };
            // A successful return can consume the next pending instruction
            // without unpacking a scalar and re-entering the trampoline.
            match result {
                Ok(value) if ret.depth > 0 => {
                    super::tick(self.fuel)?;
                    let Some(Frame::Scalar(next, live)) = self.ctx.pop(self.stats) else {
                        unreachable!("broken scalar return prefix")
                    };
                    debug_assert_eq!(next.depth + 1, ret.depth);
                    ret = next;
                    saved = live;
                    answer = value;
                }
                result => return self.finish(result, Route::Outer(0)),
            }
        }
    }

    // The same height certificate as the pure evaluator bounds this descent.
    fn eval(&mut self, body: Operand, param: &Scalar, pending: &Pending) -> Result<Scalar, Exit> {
        let Operand::Suspend(pc) = body else {
            return Ok(self.code.scalar(body, param, self.fuel)?);
        };
        *self.fuel = self.fuel.checked_sub(1).ok_or(Fault::Fuel)?;
        let wait = |live| Pending::Frame {
            pc,
            right: false,
            live,
            outer: pending,
        };
        match self.code.known.nodes[pc] {
            Node::Binary(op, left, right) => {
                let a = self.eval(left, param, &wait(param))?;
                self.right(pc, op, right, param, a, pending)
            }
            Node::Branch(test, yes, no) => {
                let b = self.eval(test, param, &wait(param))?;
                self.eval(
                    if matches!(b, Scalar::Bit(true)) {
                        yes
                    } else {
                        no
                    },
                    param,
                    pending,
                )
            }
            Node::Call { body, arg } => {
                let a = self.eval(arg, param, &wait(&Scalar::Unit))?;
                self.eval(body, &a, pending)
            }
            Node::Enter(body) => self.eval(body, &Scalar::Unit, pending),
            Node::Send { join, payload } => {
                let value = self.eval(payload, param, &wait(&Scalar::Unit))?;
                self.suspend(join, value, pending)
            }
        }
    }

    fn right(
        &mut self,
        pc: usize,
        op: Primitive,
        right: Operand,
        param: &Scalar,
        left: Scalar,
        outer: &Pending,
    ) -> Result<Scalar, Exit> {
        let pending = Pending::Frame {
            pc,
            right: true,
            live: &left,
            outer,
        };
        let b = self.eval(right, param, &pending)?;
        Ok(Scalar::binary(op, left, b)?)
    }

    fn suspend(&mut self, join: usize, payload: Scalar, pending: &Pending) -> Result<Scalar, Exit> {
        let depth = pending.spill(self.ctx, self.stats);
        Err(Exit::Send {
            join,
            depth,
            payload,
        })
    }

    fn finish(self, result: Result<Scalar, Exit>, route: Route) -> Result<Job, Stop> {
        let (join, depth, payload) = match result {
            Ok(v) => return Ok(Job::Ready(v.unpack())),
            Err(Exit::Fault(f)) => return Err(f.into()),
            Err(Exit::Send {
                join,
                depth,
                payload,
            }) => (join, usize::from(depth), payload),
        };
        let Action::Send { slot, .. } = self.code.joins[join].action else {
            unreachable!()
        };
        let route = match route {
            Route::Local(i) => Route::Local(i + depth),
            Route::Outer(i) => Route::Outer(i + depth),
        };
        self.stats.effect_sends += 1;
        self.code
            .send(self.ctx, slot, route, payload.unpack(), self.stats)
    }
}

// Base counts frames already installed by the resumption. The rest
// borrow only values live after a possible suspension.
enum Pending<'a> {
    Base(u8),
    Frame {
        pc: usize,
        right: bool,
        live: &'a Scalar,
        outer: &'a Pending<'a>,
    },
}

impl Pending<'_> {
    fn spill(&self, ctx: &mut Context, stats: &mut Stats) -> u8 {
        match *self {
            Self::Base(depth) => depth,
            Self::Frame {
                pc,
                right,
                live,
                outer,
            } => {
                let depth = outer.spill(ctx, stats);
                let ret = Return { pc, right, depth };
                ctx.push(Frame::Scalar(ret, live.clone()), stats);
                stats.joins += 1;
                depth + 1
            }
        }
    }
}

enum Exit {
    Send {
        join: usize,
        depth: u8,
        payload: Scalar,
    },
    Fault(Fault),
}

impl From<Fault> for Exit {
    fn from(fault: Fault) -> Self {
        Self::Fault(fault)
    }
}
