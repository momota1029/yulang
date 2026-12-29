//! Recursive script calls share one static register range. A return
//! address travels with its frozen caller, even across later captures.
use super::*;

#[derive(Clone)]
#[cfg_attr(
    all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) struct Call {
    pub owner: usize,
    pub args: Vec<(usize, usize)>,
    pub dest: usize,
    pub between: Vec<usize>,
    pub hidden: Arc<[(usize, usize)]>,
    // Shared code is emitted without its eventual caller's parameters.
    pub protection: Vec<(usize, Arc<[usize]>)>,
}

impl Call {
    pub(super) fn installed(&self, saved: &Snapshot, value: &Rc<Closure>) -> bool {
        if let Some(found) = value.tail_installation(saved) {
            return found;
        }
        let matches = |slot: usize| {
            slot.checked_sub(saved.first)
                .and_then(|i| saved.data.get(i))
                .is_some_and(|s| matches!(s, Slot::Closure(c) if Rc::ptr_eq(c, value)))
        };
        self.args.iter().any(|&(_, from)| matches(from))
            && !self.args.iter().any(|&(to, _)| matches(to))
    }

    pub(super) fn valid(
        &self,
        code: &Code,
        transfer: impl Fn(Option<usize>, Option<usize>) -> bool,
        external: bool,
    ) -> bool {
        let owned = code.first..code.body_end;
        code.snapshot
            && code.clauses.is_empty()
            && code.body_end == code.extent
            && owned.contains(&self.dest) != external
            && transfer(code.value, Some(self.dest))
            && self.args.windows(2).all(|w| w[0].0 < w[1].0)
            && self
                .args
                .iter()
                .all(|&(to, from)| owned.contains(&to) && transfer(Some(from), Some(to)))
    }

    pub(super) fn execute(
        &self,
        runtime: &mut Runtime,
        pc: usize,
        steps: &[Step],
        cells: &mut [Slot],
        choices: &mut Choices,
    ) -> Option<usize> {
        // ScriptCall.enter. Read overlapping sources from the frozen
        // window. Uninitialized cells must not retain old continuations.
        let code = table(steps, self.owner)?;
        let owned = code.first..code.body_end;
        let caller = Body::enter(owned.clone(), cells, choices)?;
        for &(to, from) in &self.args {
            cells[to] = if owned.contains(&from) {
                caller.main.data[from - code.first].clone()
            } else {
                cells[from].clone()
            };
        }
        choices.enter(true);
        runtime.frames.delimiter(Frame {
            owner: self.owner,
            mode: Mode::Shallow {
                detached: true,
                hidden: self.hidden.clone(),
            },
            back: Some(Return {
                charged: false,
                pc,
                dest: Some(self.dest),
                arm: None,
                caller: Some((self.owner, caller)),
            }),
        });
        Some(self.owner + 1)
    }
}

impl Body {
    // A checked procedure owns exactly one contiguous window. Record
    // pending choices and suspended actions while every cell is still live.
    // Each replaced value then belongs to the caller's frame.
    fn enter(owned: Range<usize>, cells: &mut [Slot], choices: &mut Choices) -> Option<Self> {
        cells.get(owned.clone())?;
        choices.before_writes(cells, owned.clone());
        let first = owned.start;
        let data = cells[owned]
            .iter_mut()
            .map(|cell| std::mem::replace(cell, Slot::scalar(super::super::Value::Bit(false))))
            .collect();
        Some(Self {
            main: Snapshot { first, data },
            extra: None,
        })
    }
}

impl Capture {
    // ScriptCall.enclosing. Resuming an inner action may also restore
    // an older caller of the surrounding function. All code regions
    // containing this resume instruction are nested. Protect the
    // outermost one, including returns through earlier resumptions.
    pub(super) fn conflict(&self, pc: usize, steps: &[Step]) -> Option<usize> {
        let callers = self.request.above.iter().filter_map(|w| {
            w.first()
                .back
                .as_ref()?
                .caller
                .as_ref()
                .map(|(owner, _)| *owner)
        });
        std::iter::once(self.owner)
            .chain(callers)
            .filter(|&id| id < pc && table(steps, id).is_some_and(|h| pc <= h.after))
            .min()
    }
}

#[cfg(test)]
mod tests;
