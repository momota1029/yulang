use super::evidence::{Context, Mode};
use super::lower::{Action, Entry, Finish};
use super::{Code, Env, Frame, Job, Op, Stats, Stop, V, Value, Word};
use Job::{Eval, Ready};
use std::rc::Rc;

impl V {
    fn truth(&self) -> Result<bool, Stop> {
        match self {
            V::Leaf(word) => Ok(matches!(word, Word::Scalar(Value::Bit(true)))),
            _ => Err(Stop::Stuck),
        }
    }

    fn project(self, right: bool) -> Result<Self, Stop> {
        let V::Pair(p) = self else {
            return Err(Stop::Stuck);
        };
        Ok(if right { p.1.clone() } else { p.0.clone() })
    }

    fn field(&self, label: usize) -> Result<Self, Stop> {
        let mut tail = self;
        while let V::Record(i, p) = tail {
            if label == *i {
                return Ok(p.0.clone());
            }
            tail = &p.1;
        }
        Err(Stop::Stuck)
    }
}

impl Finish {
    fn apply(self, x: V, y: V, ctx: &mut Context<'_>, stats: &mut Stats) -> Result<Job, Stop> {
        Ok(match self {
            Self::Pair => Ready(V::Pair(Rc::new((x, y)))),
            Self::Record(i) => Ready(V::Record(i, Rc::new((x, y)))),
            Self::Binary(op) => Ready(super::source::binary(op, x, y)?),
            Self::Call => ctx.call(x, y, stats)?,
            Self::Unprotected => {
                let V::Closure(body, env) = x else {
                    unreachable!("static receiver")
                };
                debug_assert!(matches!(y, V::Closure(..)));
                stats.elided += 1;
                Eval(body, env.bind(Ready(y)))
            }
        })
    }
}

fn tick(fuel: &mut usize) -> Result<(), Stop> {
    *fuel = fuel.checked_sub(1).ok_or(Stop::Fuel)?;
    Ok(())
}

impl Code<'_> {
    // Only operands proven direct are entered here. The function has
    // neither a continuation parameter nor access to handler evidence.
    fn direct(&self, pc: usize, env: &Env, fuel: &mut usize) -> Result<V, Stop> {
        tick(fuel)?;
        Ok(match self.source[pc] {
            Op::Lit(ref w) => V::Leaf(w.clone()),
            Op::EmptyRecord => V::Empty,
            Op::Lam(body) => V::Closure(body, env.keep(&self.blocks[pc].free)),
            Op::Var(i) => {
                let Ready(v) = env.get(i)? else {
                    unreachable!("direct read of suspended argument")
                };
                v
            }
            Op::LetE(x, y) => {
                let v = self.direct(x, env, fuel)?;
                self.direct(y, &env.bind(Ready(v)), fuel)?
            }
            Op::Branch(x, y, z) => {
                let b = self.direct(x, env, fuel)?.truth()?;
                self.direct(if b { y } else { z }, env, fuel)?
            }
            Op::Pair(x, y) => {
                let left = self.direct(x, env, fuel)?;
                let right = self.direct(y, env, fuel)?;
                match self.blocks[pc].binary {
                    Some(op) => super::source::binary(op, left, right)?,
                    None => V::Pair(Rc::new((left, right))),
                }
            }
            Op::Record(i, x, y) => V::Record(
                i,
                Rc::new((self.direct(x, env, fuel)?, self.direct(y, env, fuel)?)),
            ),
            Op::Fst(x) => self.direct(x, env, fuel)?.project(false)?,
            Op::Snd(x) => self.direct(x, env, fuel)?.project(true)?,
            Op::Variant(i, x) => V::Variant(i, Rc::new(self.direct(x, env, fuel)?)),
            Op::Field(i, x) => self.direct(x, env, fuel)?.field(i)?,
            _ => unreachable!("operation in a direct region"),
        })
    }

    pub fn run(&self, mode: Mode, stats: &mut Stats, fuel: usize) -> Result<V, Stop> {
        self.drive(
            Context::new(self, mode),
            stats,
            fuel,
            Eval(self.source.len() - 1, Env::default()),
        )
    }

    // The trampoline threads the current return path and evidence
    // through CPS blocks. Each direct region returns on the Rust stack.
    pub fn drive(
        &self,
        mut ctx: Context,
        stats: &mut Stats,
        mut fuel: usize,
        mut focus: Job,
    ) -> Result<V, Stop> {
        loop {
            tick(&mut fuel)?;
            let (label, env, value) = match focus {
                Eval(pc, env) => match self.blocks[pc].entry {
                    Entry::Direct | Entry::Value => {
                        stats.direct += usize::from(matches!(self.blocks[pc].entry, Entry::Direct));
                        focus = Ready(self.direct(pc, &env, &mut fuel)?);
                        continue;
                    }
                    Entry::Force(i) => {
                        focus = env.get(i)?;
                        continue;
                    }
                    Entry::Install {
                        slot,
                        body,
                        ret,
                        arm,
                    } => {
                        let wall = env.keep(&self.blocks[pc].wall_live);
                        ctx.push(
                            Frame::Handler {
                                #[cfg(test)]
                                installation: {
                                    stats.installations += 1;
                                    stats.installations
                                },
                                slot,
                                ret,
                                arm,
                                env: wall,
                            },
                            stats,
                        );
                        focus = Eval(body, env);
                        continue;
                    }
                    Entry::Mask(body) => {
                        ctx.push(Frame::Mask(pc), stats);
                        focus = Eval(body, env);
                        continue;
                    }
                    Entry::Then { input, join } => {
                        if matches!(self.blocks[input].entry, Entry::Direct) {
                            stats.direct += 1;
                            let v = self.direct(input, &env, &mut fuel)?;
                            (join, env, v)
                        } else {
                            let live = env.keep(&self.joins[join].live);
                            stats.joins += 1;
                            stats.slots += live.0.len();
                            ctx.push(Frame::Join(join, live), stats);
                            focus = Eval(input, env);
                            continue;
                        }
                    }
                },
                Ready(v) => match ctx.pop(stats) {
                    None => return Ok(v),
                    Some(Frame::Join(label, env)) => (label, env, v),
                    Some(Frame::Crossing(edge)) => {
                        focus = Ready(v.transported(edge));
                        continue;
                    }
                    Some(Frame::Mask(_) | Frame::Activation(_)) => {
                        focus = Ready(v);
                        continue;
                    }
                    Some(Frame::Handler { ret, env, .. }) => {
                        focus = Eval(ret, env.bind(Ready(v)));
                        continue;
                    }
                    Some(Frame::Finish(tag, x)) => {
                        focus = tag.apply(x, v, &mut ctx, stats)?;
                        continue;
                    }
                    Some(Frame::Restore(k)) => {
                        focus = ctx.invoke(&k, v, stats);
                        continue;
                    }
                },
            };
            focus = match self.joins[label].action {
                Action::Apply(arg) => match value {
                    V::Closure(body, closure) => {
                        let thunk = Eval(arg, env.keep(&self.blocks[arg].free));
                        Eval(body, closure.bind(thunk))
                    }
                    V::Resume(k) => {
                        // Evaluate the answer under this caller first.
                        // A second request here must save the transfer to k.
                        if matches!(self.blocks[arg].entry, Entry::Direct) {
                            stats.direct += 1;
                            let answer = self.direct(arg, &env, &mut fuel)?;
                            ctx.invoke(&k, answer, stats)
                        } else {
                            stats.joins += 1;
                            ctx.push(Frame::Restore(k), stats);
                            Eval(arg, env)
                        }
                    }
                    _ => return Err(Stop::Stuck),
                },
                Action::Bind(body) => Eval(body, env.bind(Ready(value))),
                Action::Choose(y, n) => Eval(if value.truth()? { y } else { n }, env),
                Action::Left(tag, right) => {
                    if matches!(self.blocks[right].entry, Entry::Direct) {
                        stats.direct += 1;
                        tag.apply(value, self.direct(right, &env, &mut fuel)?, &mut ctx, stats)?
                    } else {
                        stats.joins += 1;
                        ctx.push(Frame::Finish(tag, value), stats);
                        Eval(right, env)
                    }
                }
                Action::Project(right) => Ready(value.project(right)?),
                Action::Field(i) => Ready(value.field(i)?),
                Action::Tag(i) => Ready(V::Variant(i, Rc::new(value))),
                Action::Send { slot, route } => {
                    stats.captures += 1;
                    let at = match ctx.find(self, slot, route, stats) {
                        Ok(i) => i,
                        Err(weights) => {
                            return Err(Stop::Request(
                                self.keys[slot],
                                value,
                                weights,
                                ctx.save_all(stats),
                            ));
                        }
                    };
                    let (
                        Frame::Handler {
                            arm,
                            env,
                            #[cfg(test)]
                            installation,
                            ..
                        },
                        inner,
                    ) = ctx.split(at, stats)
                    else {
                        unreachable!("evidence selected a non-handler")
                    };
                    #[cfg(test)]
                    stats.chosen.push((slot, arm, installation));
                    let k = V::Resume(inner);
                    Eval(arm, env.bind(Ready(k)).bind(Ready(value)))
                }
            };
        }
    }
}
