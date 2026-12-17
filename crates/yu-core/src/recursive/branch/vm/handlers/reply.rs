//! ScriptReply.install. In h (k e) the new delimiter covers e and
//! the raw suffix of k. A request from e saves the transfer to k.
use super::*;

impl Drop for Runtime<'_> {
    fn drop(&mut self) {
        // At the depth limit, an interrupted reply may still reference
        // its caller's capture at every level. Release inner windows
        // while those callers still own their copies.
        while self.frames.cut().is_some() {}
    }
}

pub(super) struct Reply {
    pub resume: Rc<Capture>,
    end: usize,
    // The expression e reads the caller's arguments. Only the new
    // handler clauses can see the staged arguments of h.
    state: Option<Snapshot>,
}

impl Reply {
    fn state(h: &Code, cells: &[Slot]) -> Option<Option<Snapshot>> {
        if h.initial.is_empty() {
            Some(None)
        } else {
            Some(Some(Snapshot::take(
                cells,
                h.body_end..h.body_end + h.initial.len(),
            )?))
        }
    }

    fn activate(&self, cells: &mut [Slot], choices: &mut Choices) {
        if let Some(s) = &self.state {
            s.restore(cells, choices);
        }
    }

    pub(super) fn suspend(
        &self,
        h: &Code,
        request: &mut Request,
        cells: &mut [Slot],
        choices: &mut Choices,
    ) -> Option<()> {
        request.restores_arm = true;
        request.detached.push(Body {
            main: Snapshot::take(cells, h.body_end..h.limit)?,
            extra: None,
        });
        self.activate(cells, choices);
        Some(())
    }
}

impl Runtime<'_> {
    pub(super) fn begin_reply(
        &mut self,
        end: usize,
        pc: usize,
        steps: &[Step],
        cells: &mut [Slot],
        choices: &mut Choices,
    ) -> Option<usize> {
        let Step::Handler(op) = steps.get(end)? else {
            return None;
        };
        let Op::Resume {
            owner,
            dest,
            args,
            after,
            ..
        } = op.as_ref()
        else {
            return None;
        };
        let owner = *owner;
        let resume = self.answer(owner)?;
        let h = table(steps, owner)?;
        let arm = Snapshot::take(cells, h.body_end..h.limit)?;
        let state = if args.is_empty() {
            None
        } else {
            h.install(args.iter().copied().map(Some), cells, choices)?;
            let state = Reply::state(h, cells)?;
            arm.restore(cells, choices);
            state
        };
        choices.enter(true);
        self.frames.delimiter(Frame {
            owner,
            mode: Mode::Active(
                state
                    .clone()
                    .filter(|s| resume.request.touches(s.first..s.first + s.data.len())),
            ),
            back: Some(Return {
                charged: true,
                pc: after.map_or(end + 1, |block| block.end),
                dest: *dest,
                arm: Some(arm),
                caller: None,
            }),
        });
        choices.enter(false);
        self.frames.delimiter(Frame {
            owner,
            mode: Mode::Reply(Rc::new(Reply { resume, end, state })),
            back: None,
        });
        Some(pc)
    }

    pub(super) fn is_reply(&self, owner: usize, pc: usize) -> bool {
        self.frames.frames().next().is_some_and(|f| {
            f.owner == owner && matches!(&f.mode, Mode::Reply(p) if p.end + 1 == pc)
        })
    }

    pub(super) fn finish_reply(
        &mut self,
        owner: usize,
        answer: Option<usize>,
        steps: &[Step],
        cells: &mut [Slot],
        choices: &mut Choices,
    ) -> Option<usize> {
        let Mode::Reply(p) = self.frames.pop()?.mode else {
            return None;
        };
        let value = read(answer, cells);
        choices.leave()?;
        p.activate(cells, choices);
        let k = &p.resume;
        // A discarded reply never enters the work following k. Once
        // the reply returns, its saved continuation owns that work.
        let h = table(steps, owner)?;
        if let Step::Handler(op) = &steps[p.end]
            && let Op::Resume {
                after: Some(block), ..
            } = op.as_ref()
        {
            let snapshot = if block.raw_only {
                None
            } else {
                Some(Snapshot::take(cells, h.body_end..h.limit)?)
            };
            self.restore_context(owner, p.end + 1, snapshot, &k.request.above)?;
        } else {
            self.restore_reply(owner, h, &k.request.above, cells)?;
        }
        if let Some(locals) = &k.locals {
            locals.restore(cells, choices);
        }
        for body in k.request.detached.iter().rev() {
            body.restore(cells, choices);
        }
        choices.restore(&k.choices);
        put(k.request.operation(steps)?.reply, value, cells, choices)?;
        Some(k.request.send + 1)
    }

    // A new installation around an interrupted reply supplies its own
    // state. Keep the saved frame immutable for the other shots.
    pub(super) fn restore_reply(
        &mut self,
        owner: usize,
        h: &Code,
        saved: &Saved<Frame>,
        cells: &[Slot],
    ) -> Option<()> {
        if !h.initial.is_empty()
            && let Some((first, rest)) = saved.uncons()
            && first.first().owner == owner
            && let Mode::Reply(p) = &first.first().mode
        {
            self.frames.delimiter(Frame {
                owner,
                mode: Mode::Reply(Rc::new(Reply {
                    resume: p.resume.clone(),
                    end: p.end,
                    state: Reply::state(h, cells)?,
                })),
                back: None,
            });
            self.frames.restore(&rest);
        } else {
            self.frames.restore(saved);
        }
        Some(())
    }
}
