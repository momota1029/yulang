//! An arm passes the current shot to a strict function. Keep the
//! helper's real return address, depth and parameter boundaries below
//! the resumed suffix, without materializing the shot as a value.
use super::*;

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
            helper,
            window,
            answer,
            frame,
            guards,
        }) = self.prepare_forward(at, arm.pc, pass, payload)
        else {
            return Ok(false);
        };
        let answer = answer.widen(self.p.ports[arm.operation].reply.as_ref())?;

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
        let join = Origin {
            base: if pass.tail { at.base } else { start + 2 },
            calls: at.calls + usize::from(!pass.tail),
            used: at.used,
        };
        let to = Origin {
            base: at.base + shift,
            ..join
        };
        let mut younger = SmallVec::<[Mark; 4]>::from_slice(&self.marks[i + 1..]);
        self.remove_last_handler(i, table);
        self.marks.truncate(i);
        let count = guards.len();
        if count > 0 {
            self.push(Mark::Activate(self.activation + 1, count));
            self.activation += count;
            for guard in guards.into_iter().rev() {
                self.push(Mark::Cross(guard, 1, 1));
            }
        }
        self.push(Mark::Join {
            at: join,
            width: size as u32,
            pc: helper.after,
            boundaries: count,
        });
        self.marks
            .extend(younger.drain(..).map(|m| m.rebase(at, to)));
        if TRACE {
            self.report.calls += helper.hops.len() + usize::from(helper.thunk.is_some());
            self.report.tails += helper.hops.len() - usize::from(!pass.tail);
            self.report.resumes += 1;
            self.report.shallow_resumes += 1;
        }
        Ok(true)
    }

    fn prepare_forward(
        &self,
        at: Origin,
        pc: usize,
        pass: &linear::Forward,
        payload: &V,
    ) -> Option<Prepared<'a>> {
        let read = self.arm_inputs(at.base, pc, pass.end, pass.width, payload)?;
        let callee = read(pass.target)?;
        let id = match &callee {
            V::Function(id) => *id,
            V::Closure(id, c) if c.guard.is_none() && c.owners.is_empty() => *id,
            _ => return None,
        };
        let helper = linear::Helper::get(self.p, id)?;
        if helper.order.len() != pass.args.len() || helper.hops[0].1 != pass.shot {
            return None;
        }
        let owner = at.calls.checked_sub(1).map(|j| self.calls[j]);
        // A partial can inherit lexical activations in addition to
        // the callee's own. Only erase it when there are none.
        if pass.curried
            && (owner.is_some_and(|r| r.local.1 != 0)
                || matches!(self.regs.get(at.base),Some(V::Closure(_,c)) if !c.owners.is_empty()))
        {
            return None;
        }
        let mut root = owner.map(|r| r.root);
        let mut guards = SmallVec::new();
        let mut local = (0, 0);
        for (index, &(id, slot)) in helper.hops.iter().enumerate() {
            let f = &self.p.functions[id as usize];
            let mode = CallMode {
                tail: pass.tail || index != 0,
                edge: Edge::Ordinary,
            };
            // Charged calls still use the ordinary depth checks.
            let (0, next) = f.enter(self.p, id, root, mode) else {
                return None;
            };
            root = Some(next);
            let grant = f.grants + slot;
            let protected = !matches!(self.p.permissions[grant], Permission::Glob);
            let activation = self.activation + guards.len() + 1;
            local = (activation, usize::from(protected));
            if protected {
                guards.push(Transport {
                    edge: Crossing::Guard(activation),
                    grant,
                });
            }
        }
        let mut frame = if pass.tail {
            owner?
        } else {
            Return {
                pc: pass.after,
                width: pass.width + 2,
                root: 0,
                cost: 0,
                boundaries: 0,
                local,
            }
        };
        frame.root = root?;
        frame.local = local;
        frame.boundaries += guards.len();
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
            let read = shallow::inputs(&self.p.code[begin..end], 1, |x| match x {
                Src::Up(i) => input(*args.slice(self.p).get(i as usize)?),
                Src::Local(_) | Src::Take(_) => None,
                _ => input(x),
            })?;
            read(helper.input)?
        } else {
            input(helper.input)?
        };
        if answer.mobile() {
            return None;
        }
        Some(Prepared {
            helper,
            window,
            answer,
            frame,
            guards,
        })
    }
}

struct Prepared<'a> {
    helper: &'a linear::Helper,
    window: SmallVec<[V; 5]>,
    answer: V,
    frame: Return,
    guards: SmallVec<[Transport; 4]>,
}
