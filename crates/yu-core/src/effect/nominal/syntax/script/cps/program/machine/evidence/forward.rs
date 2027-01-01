//! An arm passes the current shot to a strict function. Keep the
//! helper's real return address, depth and parameter boundaries below
//! the resumed suffix, without materializing the shot as a value.
use super::*;
mod cycle;
mod range;
mod routes;

const RUN_LIMIT: usize = 32;

impl<'a, const TRACE: bool> Machine<'a, TRACE> {
    pub(super) fn forward_reply(
        &mut self,
        i: usize,
        skip: usize,
        arm: &Arm,
        pass: &linear::Forward,
        payload: &V,
    ) -> Run<bool> {
        let Mark::Handler {
            at, width, table, ..
        } = self.marks[i]
        else {
            return Err(Invalid);
        };
        if width != pass.width
            || self.positions.last() != Some(&i)
            || skip != 0 && self.positions.len() > 1
        {
            return Ok(false);
        }
        let Some(Prepared {
            after,
            trace,
            window,
            answer,
            frame,
            guards,
            extra,
        }) = self.prepare_forward(at, arm.pc, pass, payload)
        else {
            return Ok(false);
        };
        // A long cycle with alternating grants can retain only their
        // count. Require an actual scalar exit before committing that
        // path, including its call and resumption statistics.
        let mut join = after;
        let answer = if let Some(pc) = after {
            let reply = answer.widen(self.p.ports[arm.operation].reply.as_ref())?;
            if matches!(self.p.code.get(pc),Some(Instr::Return(Src::Local(j))) if *j as usize==window.len())
                && let Some(result) = self.finish_suffix(i, at, skip, &reply)
            {
                join = None;
                #[cfg(test)]
                {
                    self.report.finished_suffixes += 1;
                }
                result
            } else if matches!(guards.history, History::CountOnly) {
                return Ok(false);
            } else {
                reply
            }
        } else {
            answer
        };
        if TRACE {
            self.report.calls += trace.calls + usize::from(trace.thunk);
            self.report.tails += trace.calls - usize::from(!pass.tail);
            self.report.resumes += usize::from(after.is_some());
            self.report.shallow_resumes += usize::from(after.is_some());
        }
        #[cfg(test)]
        {
            self.report.batched_tails += trace.batched;
        }
        let Some(after) = join else {
            return self.finish_arm(i, at, pass, payload, guards.count, answer);
        };

        // The incoming call replaces its caller in tail position.
        // Otherwise keep the arm's payload and its now dead shot.
        let old = self.regs.len();
        let start = if pass.tail {
            self.calls[at.calls - 1] = frame;
            at.base
        } else {
            self.calls.insert(at.calls, frame);
            self.regs.extend([payload.clone(), V::Unit]);
            at.base + width as usize
        };
        let size = window.len();
        self.regs.extend(window);
        if skip != 0 {
            // A detached caller cannot read its old prefix. Avoid
            // retaining references that the packet path would drop.
            if pass.tail {
                self.regs[at.base..at.base + skip].fill(V::Unit);
            } else {
                self.regs.resize(self.regs.len() + skip, V::Unit);
            }
        } else if !pass.tail {
            self.regs.extend_from_within(at.base..start);
        }
        let shift = self.regs.len() - old;
        self.regs[start..].rotate_right(shift);
        self.base += shift;
        self.regs.push(answer);
        self.used += extra;
        let join = Origin {
            base: if pass.tail { at.base } else { start + 2 },
            calls: at.calls + usize::from(!pass.tail),
            used: at.used + extra,
        };
        let to = Origin {
            base: at.base + shift,
            ..join
        };
        let mut younger = SmallVec::<[Mark; 4]>::from_slice(&self.marks[i + 1..]);
        self.remove_last_handler(i, table);
        self.marks.truncate(i);
        let count = guards.count;
        if count > 0 {
            self.push(Mark::Activate(self.activation + 1, count));
            self.activation += count;
            for (guard, n) in guards.runs.into_iter().rev() {
                self.push(Mark::Cross(guard, n, 1));
            }
        }
        self.push(Mark::Join {
            at: join,
            width: size as u32,
            pc: after,
            boundaries: count,
        });
        self.marks
            .extend(younger.drain(..).map(|m| m.rebase(at, to)));
        Ok(true)
    }

    fn finish_arm(
        &mut self,
        i: usize,
        at: Origin,
        pass: &linear::Forward,
        payload: &V,
        guards: usize,
        result: V,
    ) -> Run<bool> {
        while self.marks.len() > i {
            self.pop().ok_or(Invalid)?;
        }
        self.restore(at, pass.width);
        self.activation += guards;
        if pass.tail {
            self.returned(result)?;
        } else {
            self.regs.extend([payload.clone(), V::Unit, result]);
            self.pc = pass.after;
        }
        Ok(true)
    }

    fn prepare_forward(
        &self,
        at: Origin,
        pc: usize,
        pass: &linear::Forward,
        payload: &V,
    ) -> Option<Prepared> {
        let prefix = if pc == pass.end {
            None
        } else {
            Some(self.arm_inputs(at.base, pc, pass.end, pass.width, payload)?)
        };
        let read = |x| match &prefix {
            Some(f) => f(x),
            None => self.arm_value(at.base, pass.width, payload, x),
        };
        let callee = read(pass.target)?;
        let id = match &callee {
            V::Function(id) => *id,
            V::Closure(id, c) if c.guard.is_none() && c.owners.is_empty() => *id,
            _ => return None,
        };
        let owner = at.calls.checked_sub(1).map(|j| self.calls[j]);
        // A partial can inherit lexical activations in addition to
        // the callee's own. Only erase it when there are none.
        if pass.curried
            && (owner.is_some_and(|r| r.local.1 != 0)
                || matches!(self.regs.get(at.base),Some(V::Closure(_,c)) if !c.owners.is_empty()))
        {
            return None;
        }
        let helper = match linear::Dispatch::get(self.p, id)? {
            linear::Dispatch::Straight(h) => h,
            linear::Dispatch::Branch(slots) => {
                if slots.len() != pass.args.len() {
                    return None;
                }
                let routes = slots
                    .get(pass.shot)?
                    .get_or_init(|| linear::routes::Routes::build(self.p, id, pass.shot))
                    .as_ref()?;
                return self.follow::<false>(pass, owner, callee, id, routes, read);
            }
        };
        if helper.order.len() != pass.args.len() || helper.hops[0].1 != pass.shot {
            return None;
        }
        let mut path = Path::new(pass, owner)?;
        for (index, &(id, slot)) in helper.hops.iter().enumerate() {
            self.hop(
                &mut path,
                id,
                slot,
                CallMode {
                    tail: pass.tail || index != 0,
                    edge: Edge::Ordinary,
                },
                1,
            )?;
        }
        if path.extra != 0 {
            return None;
        }
        let mut window = SmallVec::<[V; 5]>::new();
        window.push(if helper.hops.len() == 1 {
            callee
        } else {
            V::Function(helper.hops.last()?.0)
        });
        for &slot in &helper.order {
            if slot == pass.shot {
                window.push(V::Unit);
            } else {
                let v = read(pass.args[slot])?;
                if v.mobile() {
                    return None;
                }
                window.push(v);
            }
        }
        let input = |src| match src {
            Src::Local(i) | Src::Take(i) => window.get(i as usize).cloned(),
            Src::Up(i) => {
                let V::Closure(_, c) = &window[0] else {
                    return None;
                };
                c.captures.get(i as usize).cloned()
            }
            Src::Peer(_) | Src::CapturedShot(_) | Src::Shot(_) => None,
            _ => self.read_at(at.base, src).ok(),
        };
        let answer = if let Some((args, begin, end)) = helper.thunk {
            shallow::input(&self.p.code[begin..end], 1, helper.input, |x| match x {
                Src::Up(i) => input(*args.slice(self.p).get(i as usize)?),
                Src::Local(_) | Src::Take(_) => None,
                _ => input(x),
            })?
        } else {
            input(helper.input)?
        };
        if answer.mobile() {
            return None;
        }
        path.trace.thunk = helper.thunk.is_some();
        Some(path.finish(Some(helper.after), window, answer))
    }

    fn hop(&self, path: &mut Path, id: u32, slot: usize, mode: CallMode, n: usize) -> Option<()> {
        let f = &self.p.functions[id as usize];
        let (cost, root) = f.enter(self.p, id, path.root, mode);
        if root == SCALAR || (n > 1 && (cost != 0 || Some(root) != path.root)) {
            return None;
        }
        path.root = Some(root);
        path.frame.root = root;
        path.extra += cost;
        path.frame.cost += cost;
        path.trace.calls += n;
        let grant = f.grants + slot;
        let protected = !matches!(self.p.permissions[grant], Permission::Glob);
        let first = self
            .activation
            .checked_add(path.guards.count)?
            .checked_add(1)?;
        path.frame.local = (first, 0);
        if protected {
            let last = first.checked_add(n - 1)?;
            path.frame.local = (last, 1);
            path.frame.boundaries += n;
            path.guards.count += n;
            if matches!(path.guards.history, History::CountOnly) {
                return Some(());
            }
            if let Some((t, len)) = path.guards.runs.last_mut()
                && t.grant == grant
            {
                *len += n;
            } else {
                if path.guards.runs.len() >= RUN_LIMIT {
                    if matches!(path.guards.history, History::Cycle) {
                        path.guards.history = History::CountOnly;
                        return Some(());
                    }
                    return None;
                }
                path.guards.runs.push((
                    Transport {
                        edge: Crossing::Guard(first),
                        grant,
                    },
                    n,
                ));
            }
        }
        Some(())
    }
}

#[derive(Default)]
enum History {
    #[default]
    Exact,
    // A partial last period can itself exhaust the run budget.
    Cycle,
    CountOnly,
}

#[derive(Default)]
struct Guards {
    count: usize,
    history: History,
    runs: SmallVec<[(Transport, usize); 4]>,
}

#[derive(Default)]
struct Counts {
    calls: usize,
    thunk: bool,
    #[cfg(test)]
    batched: usize,
}

struct Path {
    root: Option<u32>,
    frame: Return,
    extra: usize,
    guards: Guards,
    trace: Counts,
}

impl Path {
    fn new(pass: &linear::Forward, owner: Option<Return>) -> Option<Self> {
        let frame = if pass.tail {
            owner?
        } else {
            Return {
                pc: pass.after,
                width: pass.width + 2,
                root: 0,
                cost: 0,
                boundaries: 0,
                local: (0, 0),
            }
        };
        Some(Self {
            root: owner.map(|o| o.root),
            frame,
            extra: 0,
            guards: Guards::default(),
            trace: Counts::default(),
        })
    }

    fn finish(self, after: Option<usize>, window: SmallVec<[V; 5]>, answer: V) -> Prepared {
        Prepared {
            after,
            window,
            answer,
            frame: self.frame,
            guards: self.guards,
            extra: self.extra,
            trace: self.trace,
        }
    }
}

struct Prepared {
    after: Option<usize>,
    window: SmallVec<[V; 5]>,
    answer: V,
    frame: Return,
    guards: Guards,
    extra: usize,
    trace: Counts,
}
