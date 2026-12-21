//! The operation number picks a column. Merge that column with the
//! protection boundaries, newest first. Positions belong to one caller.
use super::crossing::{Crossing, Visibility};
use super::route::Route;
use super::slices::{Saved, Views};
use super::{Boundary, Code, Frame, Job, Op, Permission, Stats, Stop, V};
use std::collections::BTreeMap;

pub type Weights = BTreeMap<usize, i128>;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Mode {
    Scan,
    Index,
    JumpScan,
    JumpIndex,
    // Same evidence as JumpScan. No individual index updates on transfer.
    Bulk,
    Slices,
    Adaptive,
}

impl Mode {
    #[cfg(test)]
    pub const ALL: [Self; 7] = [
        Self::Scan,
        Self::Index,
        Self::JumpScan,
        Self::JumpIndex,
        Self::Bulk,
        Self::Slices,
        Self::Adaptive,
    ];

    pub fn jumps(self) -> bool {
        matches!(
            self,
            Self::JumpScan | Self::JumpIndex | Self::Bulk | Self::Slices | Self::Adaptive
        )
    }
}

struct Evidence<'a> {
    column: Option<&'a [Option<usize>]>,
    handlers: Vec<Vec<usize>>,
    masks: Vec<usize>,
}

impl Evidence<'_> {
    fn column(&self, slot: usize) -> Option<usize> {
        match self.column {
            None => Some(slot),
            Some(columns) => columns[slot],
        }
    }

    fn row(&mut self, frame: &Frame) -> Option<&mut Vec<usize>> {
        match frame {
            Frame::Handler { slot, .. } => {
                let i = self.column(*slot)?;
                Some(&mut self.handlers[i])
            }
            Frame::Mask(_) | Frame::Crossing(_) | Frame::Activation(_) => Some(&mut self.masks),
            _ => None,
        }
    }
}

pub struct Context<'a> {
    stack: Vec<Frame>,
    views: Views,
    joins: &'a [super::lower::Join],
    mode: Mode,
    next_activation: usize,
    index: Option<Evidence<'a>>,
}

impl<'a> Context<'a> {
    pub fn new(code: &'a Code<'_>, mode: Mode) -> Self {
        let (width, column) = match mode {
            Mode::Scan | Mode::JumpScan | Mode::Bulk | Mode::Slices | Mode::Adaptive => (0, None),
            Mode::Index => (code.keys.len(), None),
            Mode::JumpIndex => (code.directory.width, Some(code.directory.column.as_slice())),
        };
        Self {
            stack: Vec::new(),
            views: Views::default(),
            joins: &code.joins,
            mode,
            next_activation: 0,
            index: (width > 0).then(|| Evidence {
                column,
                handlers: vec![Vec::new(); width],
                masks: vec![],
            }),
        }
    }

    pub fn push(&mut self, f: Frame, stats: &mut Stats) {
        if let Some(row) = self.index.as_mut().and_then(|e| e.row(&f)) {
            stats.registrations += 1;
            row.push(self.stack.len());
        }
        self.stack.push(f);
    }

    pub fn pop(&mut self, stats: &mut Stats) -> Option<Frame> {
        if self.views.installed() {
            return self.views.pop(&mut self.stack, stats);
        }
        let f = self.stack.pop()?;
        if let Some(row) = self.index.as_mut().and_then(|e| e.row(&f)) {
            let prior = row.pop();
            debug_assert_eq!(prior, Some(self.stack.len()));
        }
        Some(f)
    }

    // Saved frames contain no absolute evidence positions. Crossing a
    // handler on the way out preserves it in the next resumption.
    pub fn take_all(&mut self, stats: &mut Stats) -> Saved {
        // An unhandled request drains the entire path, including its index.
        self.index = None;
        if self.views.installed() {
            self.views.take(&mut self.stack, 0, stats).compact(stats)
        } else {
            Saved::Flat(std::mem::take(&mut self.stack).into())
        }
    }

    pub fn capture(
        &mut self,
        at: usize,
        registers: Option<std::rc::Rc<super::execute::Registers>>,
        stats: &mut Stats,
    ) -> (Frame, Saved) {
        if let Some(bank) = registers {
            if self.views.len(&self.stack) == at + 1 {
                return (self.pop(stats).unwrap(), Saved::Registers(bank));
            }
            // Other frames (possibly handlers) remain below the bank.
            // A private suffix can move straight into the published array.
            if self.index.is_none() && !self.views.installed() {
                let frames = self
                    .stack
                    .drain(at + 1..)
                    .chain(std::iter::once(Frame::Registers(bank)))
                    .collect();
                return (self.stack.pop().unwrap(), Saved::Flat(frames));
            }
            self.push(Frame::Registers(bank), stats);
        }
        self.split(at, stats)
    }

    pub fn split(&mut self, at: usize, stats: &mut Stats) -> (Frame, Saved) {
        if self.views.installed() {
            let inner = self
                .views
                .take(&mut self.stack, at + 1, stats)
                .compact(stats);
            return (self.pop(stats).unwrap(), inner);
        }
        if matches!(self.mode, Mode::Bulk | Mode::Slices | Mode::Adaptive) {
            debug_assert!(self.index.is_none());
            let inner = self.stack.split_off(at + 1);
            return (self.stack.pop().unwrap(), Saved::Flat(inner.into()));
        }
        let mut inner = Vec::with_capacity(self.stack.len() - at - 1);
        while self.stack.len() > at + 1 {
            inner.push(self.pop(stats).unwrap());
        }
        inner.reverse();
        (self.pop(stats).unwrap(), Saved::Flat(inner.into()))
    }

    // The caller contributes both evidence and its return path. Only
    // an evaluated answer may enter here, including after a nested send.
    pub fn invoke(&mut self, saved: &Saved, answer: V, stats: &mut Stats) -> Job {
        stats.resumes += 1;
        stats.restored += saved.len();
        if let Saved::Registers(bank) = saved {
            return Job::Replay(bank.clone(), answer);
        }
        if self.mode == Mode::Slices
            || (self.mode == Mode::Adaptive && saved.prefer_views(self.joins))
        {
            self.views.install(&self.stack, saved, stats);
        } else {
            // A register return is the next instruction. Install only
            // the context underneath it, including any skipped handlers.
            if let Saved::Flat(frames) = saved
                && let Some((Frame::Registers(bank), outer)) = frames.split_last()
            {
                self.restore(outer, stats);
                return Job::Replay(bank.clone(), answer);
            }
            saved.visit(|frames, range| self.restore(&frames[range], stats));
        }
        Job::Ready(answer)
    }

    fn restore(&mut self, frames: &[Frame], stats: &mut Stats) {
        stats.copied += frames.len();
        if self.index.is_none() {
            self.stack.extend_from_slice(frames);
        } else {
            for f in frames {
                self.push(f.clone(), stats);
            }
        }
    }

    // Each source execution starts closed. A callable argument carries
    // its own dynamic activation, including when it is passed on again.
    // Entering a resumption reinstalls the frames above the new crossings.
    pub fn call(&mut self, mut f: V, mut arg: V, stats: &mut Stats) -> Result<Job, Stop> {
        while let V::Crossed(edge, inner) = f {
            stats.crossings += 1;
            arg = arg.transported(edge.inverse());
            self.push(Frame::Crossing(edge), stats);
            f = std::rc::Rc::unwrap_or_clone(inner);
        }
        match f {
            V::Closure(body, closure) => {
                if matches!(arg, V::Closure(..) | V::Resume(..) | V::Crossed(..)) {
                    let id = self.next_activation;
                    self.next_activation += 1;
                    stats.activations += 1;
                    self.push(Frame::Activation(id), stats);
                    arg = arg.transported(Crossing::Guard(id));
                }
                Ok(Job::Eval(body, closure.bind(Job::Ready(arg))))
            }
            V::Resume(k) => Ok(self.invoke(&k, arg, stats)),
            _ => Err(Stop::Stuck),
        }
    }

    pub fn find(
        &self,
        code: &Code<'_>,
        slot: usize,
        route: Route,
        stats: &mut Stats,
    ) -> Result<usize, Weights> {
        let len = self.views.len(&self.stack);
        let result = match if self.mode.jumps() {
            route
        } else {
            Route::Outer(0)
        } {
            Route::Local(d) => {
                let i = len.checked_sub(d + 1).expect("missing certified prefix");
                assert!(
                    matches!(self.views.get(&self.stack, i), Frame::Handler { slot: h, .. } if *h == slot)
                );
                stats.jumps += 1;
                Ok(i)
            }
            Route::Outer(skip) => {
                let end = len.checked_sub(skip).expect("missing certified prefix");
                self.lookup(code, slot, stats, self.index.as_ref(), end)
            }
        };
        #[cfg(test)]
        assert_eq!(
            result,
            self.lookup(code, slot, &mut Stats::default(), None, len)
        );
        result
    }

    fn lookup(
        &self,
        code: &Code<'_>,
        slot: usize,
        stats: &mut Stats,
        index: Option<&Evidence<'_>>,
        end: usize,
    ) -> Result<usize, Weights> {
        let mut weights = Weights::new();
        let mut visibility = Visibility::default();
        let mut visit = |i: usize, frame: &Frame| {
            stats.probes += 1;
            match frame {
                Frame::Handler { slot: k, .. } if *k == slot && weights.is_empty() => {
                    visibility.offer(i)
                }
                Frame::Crossing(edge) => {
                    visibility.cross(*edge);
                    false
                }
                Frame::Activation(id) => {
                    visibility.activate(*id);
                    false
                }
                Frame::Mask(pc) => {
                    let Op::Boundary(b, _) = &code.source[*pc] else {
                        unreachable!()
                    };
                    let (id, permission, delta) = match b {
                        Boundary::Protect(i, p) => (i, p, 1),
                        Boundary::Release(i, p) => (i, p, -1),
                    };
                    let allowed = match permission {
                        Permission::Hidden => false,
                        Permission::Glob => true,
                        Permission::Only(keys) => keys.contains(&code.keys[slot].0),
                    };
                    if !allowed {
                        // Each live frame contributes at most one signed unit.
                        let value = weights.entry(*id).or_default();
                        *value += delta;
                        if *value == 0 {
                            weights.remove(id);
                        }
                    }
                    false
                }
                _ => false,
            }
        };
        if let Some(e) = index {
            let col = e
                .column(slot)
                .expect("dynamic operation missing from directory");
            let mut handlers = e.handlers[col].as_slice();
            let mut masks = e.masks.as_slice();
            // A skipped prefix contains neither a mask nor this key.
            debug_assert!(handlers.last().is_none_or(|&i| i < end));
            debug_assert!(masks.last().is_none_or(|&i| i < end));
            while !handlers.is_empty() || !masks.is_empty() {
                let row = if handlers.last() > masks.last() {
                    &mut handlers
                } else {
                    &mut masks
                };
                let (&i, rest) = row.split_last().unwrap();
                *row = rest;
                if visit(i, &self.stack[i]) {
                    break;
                }
            }
        } else {
            let mut i = end;
            self.views.find(&self.stack, end, |frame| {
                i -= 1;
                visit(i, frame)
            });
        }
        visibility.select().ok_or(weights)
    }
}
