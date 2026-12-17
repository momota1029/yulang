//! Record the entire immutable input before the first cut, then the
//! actual state after *each* crossing and the code address selected by
//! dispatch. No visibility test is called by the recorder.
use super::{super::*, REPORT};
use std::collections::HashMap;

#[derive(Default)]
struct Ids(HashMap<*const (), usize>);

impl Ids {
    fn key(&mut self, address: *const ()) -> usize {
        let n = self.0.len();
        *self.0.entry(address).or_insert(n)
    }

    fn id<T: ?Sized>(&mut self, x: &Rc<T>) -> usize {
        self.key(Rc::as_ptr(x).cast())
    }

    fn state(&mut self, r: &Request) -> String {
        let installed: Vec<_> = r
            .installations
            .iter()
            .map(|(owner, v)| {
                let value = v.as_ref().map_or_else(
                    || "none".to_owned(),
                    |c| format!("some ({}, none)", self.id(c)),
                );
                format!("({owner}, {value})")
            })
            .collect();
        format!(
            "⟨{:?}, {:?}, [{}]⟩",
            r.hidden.read(),
            r.protected,
            installed.join(", ")
        )
    }

    fn snapshot(&mut self, call: &Call, saved: &Snapshot) -> String {
        let mut ids = |from| {
            call.args
                .iter()
                .filter_map(|&(dst, src)| {
                    let slot = if from { src } else { dst };
                    match saved.data.get(slot.checked_sub(saved.first)?)? {
                        Slot::Closure(c) => Some(self.id(c)),
                        _ => None,
                    }
                })
                .collect::<Vec<_>>()
        };
        let from = ids(true);
        let to = ids(false);
        format!("some ({}, {from:?}, {to:?})", self.id(&saved.data))
    }

    fn boundary(&mut self, frame: &Frame, steps: &[Step]) -> String {
        let Some((back, op)) = frame.back.as_ref().and_then(|b| {
            let Step::Handler(op) = steps.get(b.pc.checked_sub(1)?)? else {
                return None;
            };
            Some((b, &**op))
        }) else {
            return ".plain".into();
        };
        match op {
            Op::Invoke(call) => {
                let saved = back
                    .caller
                    .as_ref()
                    .map_or_else(|| "none".into(), |(_, s)| self.snapshot(call, &s.main));
                format!(
                    "(.invoke {:?} ({saved}) {:?})",
                    call.between, call.protection
                )
            }
            Op::Resume { between, .. } => {
                let guards: Vec<_> = between.iter().map(|x| (x.handler, &x.scopes)).collect();
                format!("(.resume {guards:?})")
            }
            _ => ".plain".into(),
        }
    }

    fn mode(&mut self, frame: &Frame, steps: &[Step]) -> String {
        match &frame.mode {
            Mode::Active(_) => {
                let clauses: Vec<_> = table(steps, frame.owner)
                    .unwrap()
                    .clauses
                    .iter()
                    .map(|x| (x.operation, x.entry))
                    .collect();
                format!(".active {clauses:?}")
            }
            Mode::Shallow { hidden, .. } => {
                format!(".shallow {hidden:?} {}", self.boundary(frame, steps))
            }
            _ => ".idle".into(),
        }
    }
}

pub(in super::super) struct Search {
    ids: Ids,
    initial: Vec<usize>,
    inputs: String,
    visits: Vec<String>,
}

impl Search {
    pub(in super::super) fn begin(
        stack: &Stack<Frame>,
        q: &Send,
        r: &Request,
        steps: &[Step],
        start: usize,
    ) -> Option<Self> {
        REPORT.with_borrow(Option::is_some).then(|| {
            let mut ids = Ids::default();
            let initial = ids.state(r);
            let heads: Vec<_> = stack
                .delimiters()
                .map(|frame| format!("⟨{}, {}⟩", frame.owner, ids.mode(frame, steps)))
                .collect();
            let inputs = format!(
                "Yulang.RequestSearch.check {} {:?} {:?} {initial} {start} [{}]",
                q.operation,
                q.hidden,
                q.protected,
                heads.join(", ")
            );
            if start != 0 {
                REPORT.with_borrow_mut(|r| r.as_mut().unwrap().cover("dispatch retry", true));
            }
            Search {
                ids,
                initial: q.hidden.to_vec(),
                inputs,
                visits: vec![],
            }
        })
    }

    pub(in super::super) fn visit(&mut self, id: usize, r: &Request) {
        self.visits.push(format!("({id}, {})", self.ids.state(r)));
    }

    pub(in super::super) fn finish(self, hit: Option<(usize, usize, usize)>) {
        REPORT.with_borrow_mut(|r| {
            let lines = r.as_mut().unwrap();
            lines.cover("dispatch hit", hit.is_some());
            lines.cover("dispatch end", hit.is_none());
            lines.cover(
                "visible recursive caller",
                hit.is_some_and(|(id, _, _)| self.initial.contains(&id)),
            );
            let answer = hit.map_or_else(|| "none".into(), |tuple| format!("some {tuple:?}"));
            lines.insert(format!(
                "{} ([{}], {answer}) = true",
                self.inputs,
                self.visits.join(", ")
            ));
        });
    }
}
