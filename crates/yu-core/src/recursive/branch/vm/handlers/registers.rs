//! Yulang.ResumerRegisters. A recursive call can own the entire register
//! range of a handler, including the currently live parameters of a shot.
//! Save only private ranges. A register snapshot is not a choice boundary.
use super::*;

impl Code {
    /// GuardActivation.installed. A *later* shot can restore a larger
    /// window than the one crossing the current request. Keep exactly
    /// the lexical arguments until the clause or value arm is reached.
    /// The active frame and its pending guards share this one capture.
    pub(super) fn parameters(&self, cells: &[Slot]) -> Option<Option<Snapshot>> {
        if self.initial.is_empty() {
            return Some(None);
        }
        let span = self.body_end..self.body_end + self.initial.len();
        Some(Some(Snapshot::take(cells, span)?))
    }
}

impl Request {
    /// Test interval intersection before copying any cells.
    pub(super) fn touches(&self, span: Range<usize>) -> bool {
        !span.is_empty()
            && self.detached.iter().any(|body| {
                body.main.intersects(&span)
                    || body.extra.as_ref().is_some_and(|s| s.intersects(&span))
            })
    }

    /// A skipped frame transfers control outwards. Restore the caller
    /// before searching its handlers, saving the interrupted computation
    /// in the opposite order for every later shot of the same request.
    pub(super) fn skip(
        &mut self,
        frame: &Frame,
        h: &Code,
        steps: &[Step],
        cells: &mut [Slot],
        choices: &mut Choices,
    ) -> Option<()> {
        let back = frame.back.as_ref();
        match &frame.mode {
            Mode::Reply(p) => {
                p.suspend(h, self, cells, choices)?;
                self.boundaries += 1;
            }
            Mode::Pending(_) => self.restores_arm = true,
            Mode::Shallow { detached: true, .. } => {
                self.boundaries += 1;
                if let Some((outer, parent)) = back.and_then(|b| b.caller.as_ref()) {
                    self.detached
                        .push(Body::take(table(steps, *outer)?, cells)?);
                    parent.restore(cells, choices);
                } else {
                    self.detached.push(Body::take(h, cells)?);
                }
            }
            _ => (),
        }
        if let Some(back) = back {
            self.boundaries += usize::from(back.charged);
            if let Some(arm) = &back.arm {
                self.restores_arm = true;
                if !arm.data.is_empty() {
                    self.detached.push(Body {
                        main: Snapshot::take(cells, arm.first..arm.first + arm.data.len())?,
                        extra: None,
                    });
                    arm.restore(cells, choices);
                }
            }
        }
        Some(())
    }
}

impl Snapshot {
    fn intersects(&self, span: &Range<usize>) -> bool {
        !self.data.is_empty() && self.first < span.end && span.start < self.first + self.data.len()
    }
}
