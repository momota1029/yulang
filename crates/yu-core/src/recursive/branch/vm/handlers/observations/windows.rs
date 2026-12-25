//! Physical witnesses for WindowScriptCuts and WindowScriptRestore.
//!
//! Numbers identify live buffers, including the private Vec transferred
//! by Stack::cut. The recorder reads both endpoints of every actual
//! descriptor. It neither predicts the next hit nor rebuilds a restore.
use super::{super::*, REPORT, Report};
use crate::effect::stack::Window;
use std::{cell::Cell, collections::HashMap};

fn shape(mode: &Mode) -> &'static str {
    match mode {
        Mode::Active(_) => "active",
        Mode::Shallow { .. } | Mode::Boundary(..) => "shallow",
        Mode::Pending(_) => "pending",
        Mode::Repeat { .. } => "repeat",
        Mode::Value => "value",
        Mode::Answer(..) => "answer",
        Mode::Reply(_) => "reply",
    }
}

#[derive(Clone, Default)]
struct Buffers {
    live: HashMap<*const Frame, usize>,
    next: usize,
}

impl Buffers {
    fn array(&mut self, cells: &[Frame]) -> String {
        if cells.is_empty() {
            return "[]".to_owned();
        }
        let id = *self.live.entry(cells.as_ptr()).or_insert_with(|| {
            let id = self.next;
            self.next += 1;
            id
        });
        let rows: Vec<_> = cells
            .iter()
            .map(|f| format!("({id},{},.{})", f.owner, shape(&f.mode)))
            .collect();
        format!("[{}]", rows.join(","))
    }

    fn descriptor(&mut self, w: &Window<Frame>) -> String {
        let (cells, lo, hi) = w.layout();
        format!("⟨{lo},{hi},{}⟩", self.array(cells))
    }

    fn windows<'a>(&mut self, ws: impl Iterator<Item = &'a Window<Frame>>) -> String {
        let data: Vec<_> = ws.map(|w| self.descriptor(w)).collect();
        format!("[{}]", data.join(","))
    }

    fn layout(&mut self, frames: &Stack<Frame>) -> String {
        let (fresh, old) = frames.layout();
        format!("⟨{},{}⟩", self.array(fresh), self.windows(old.iter()))
    }

    // Scope buffer identities to one transfer. Only saved windows
    // keep an allocation alive through the interval before the shot.
    fn suspended(&self, saved: &Saved<Frame>) -> Self {
        let live = saved
            .iter()
            .map(|w| {
                let key = w.layout().0.as_ptr();
                (key, self.live[&key])
            })
            .collect();
        Self {
            live,
            next: self.next,
        }
    }
}

pub(super) struct Cuts {
    ids: Buffers,
    before: String,
    prior: String,
    visits: Vec<String>,
}

impl Cuts {
    pub(super) fn begin(frames: &Stack<Frame>, prior: &Saved<Frame>) -> Self {
        let mut ids = Buffers::default();
        Self {
            before: ids.layout(frames),
            prior: ids.windows(prior.iter()),
            visits: Vec::new(),
            ids,
        }
    }

    pub(super) fn visit(&mut self, w: &Window<Frame>) {
        self.visits.push(self.ids.descriptor(w));
    }

    pub(super) fn finish(
        mut self,
        out: &mut Report,
        input: String,
        kept: &Saved<Frame>,
        frames: &Stack<Frame>,
    ) -> Rc<Origin> {
        let retained = self.ids.windows(kept.iter());
        let remainder = self.ids.layout(frames);
        let pass = out.group(format!(
            "Yulang.UnifiedInference.SequentialExecution.Windows.Script.Weights.Debt.check {input} ⟨{},{},[{}],{retained},{remainder}⟩",
            self.before,
            self.prior,
            self.visits.join(",")
        ));
        Rc::new(Origin {
            pass,
            ids: self.ids.suspended(kept),
            resumed: Cell::new(false),
        })
    }
}

pub(in super::super) struct Origin {
    pass: Rc<str>,
    ids: Buffers,
    resumed: Cell<bool>,
}

pub(in super::super) struct Shot {
    origin: Rc<Origin>,
    ids: Buffers,
    input: String,
}

impl Request {
    fn observe(&self, frames: &Stack<Frame>, action: impl FnOnce() -> String) -> Option<Shot> {
        let origin = self.origin.as_ref()?.clone();
        let mut ids = origin.ids.clone();
        let input = format!(
            "{},{},{}",
            action(),
            ids.layout(frames),
            ids.windows(self.above.iter()),
        );
        Some(Shot { origin, ids, input })
    }

    pub(in super::super) fn observe_host(&self, frames: &Stack<Frame>) -> Option<Shot> {
        self.observe(frames, || ".host".to_owned())
    }

    pub(in super::super) fn observe_resume(
        &self,
        frames: &Stack<Frame>,
        owner: usize,
        active: bool,
        context: bool,
        arguments: bool,
    ) -> Option<Shot> {
        self.observe(frames, || {
            format!(".resume {owner} {active} {context} {arguments}")
        })
    }
}

impl Shot {
    pub(in super::super) fn finish(mut self, frames: &Stack<Frame>, saved: &Saved<Frame>) {
        // A context or rebound reply can allocate one new window.
        let fresh = self.ids.next;
        let restored = self.ids.layout(frames);
        let intact = self.ids.windows(saved.iter());
        REPORT.with_borrow_mut(|report| {
            let out = report.as_mut().unwrap();
            out.cover("restore skipped", saved.iter().next().is_some());
            out.cover("restore repeated", self.origin.resumed.replace(true));
            out.cover("restore rebound", self.ids.next > fresh);
            out.project(
                &self.origin.pass,
                format!("⟨{},{fresh},{restored},{intact}⟩", self.input),
            );
        });
    }
}
