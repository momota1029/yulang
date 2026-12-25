//! Record the entire immutable input before the first cut, then the
//! actual state after *each* crossing and the code address selected by
//! dispatch. No visibility test is called by the recorder.
use super::{super::*, Origin, REPORT, permission, windows::Cuts};
use crate::effect::stack::Window;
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

    fn stamp(&mut self, ptr: Option<*const ()>) -> String {
        ptr.map_or_else(|| "none".into(), |p| format!("some {}", self.key(p)))
    }

    // Hold the original operands across guard rejections. The source
    // closures keep their complete histories alive and a weak stamp keeps
    // the identity of a retired allocation distinct from every live one.
    fn sources(&mut self, q: &Send, values: &[Rc<Closure>]) -> String {
        let parent = q.installations.first().map_or(0, |x| x.2);
        let mut sources = Vec::new();
        assert_eq!(q.installations.len(), values.len());
        for (&(owner, _, key), value) in q.installations.iter().zip(values) {
            assert_eq!(key, parent);
            let mut at = value;
            let mut links = Vec::new();
            while let Some((previous, grant, tail)) = at.transfer() {
                let allowed = permission(grant);
                links.push(format!(
                    "({}, {allowed}, {})",
                    self.id(at),
                    self.stamp(tail)
                ));
                at = previous;
            }
            REPORT.with_borrow_mut(|r| {
                let report = r.as_mut().unwrap();
                report.cover("grant link", !links.is_empty());
                report.cover("grant chain", links.len() > 1);
            });
            sources.push(format!(
                "({owner}, {}, [{}])",
                self.id(at),
                links.join(", ")
            ));
        }
        format!("[{}]", sources.join(", "))
    }

    fn state(&mut self, r: &Request) -> String {
        let installed: Vec<_> = r
            .installations
            .iter()
            .map(|(owner, v)| {
                let value = v.as_ref().map_or_else(
                    || "none".to_owned(),
                    |c| {
                        let stamp = self.stamp(c.transfer().and_then(|x| x.2));
                        format!("some ({}, {stamp})", self.id(c))
                    },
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
            Op::Resume { between, .. } => resume(between),
            _ => ".plain".into(),
        }
    }

    // A reply names its passage, so whether a boundary opens is an input
    // of the search. Follow the frames in the order of the search.
    fn mode(
        &mut self,
        q: &Send,
        left: &mut Vec<Weak<Capture>>,
        frame: &Frame,
        steps: &[Step],
    ) -> String {
        match &frame.mode {
            Mode::Reply(reply) => match &reply.passage {
                Some(p) if p.hidden.iter().any(|&(op, _)| op == q.operation) => {
                    left.push(Rc::downgrade(&reply.resume));
                    let guards: Vec<_> = p.hidden.iter().map(|&(op, _)| (op, [p.at])).collect();
                    format!(".shallow {:?} (.invoke [] none {guards:?})", p.hidden)
                }
                _ => ".idle".into(),
            },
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
            Mode::Boundary(site, entrance) => {
                let Step::Handler(op) = &steps[*site] else {
                    panic!("missing reinstallation")
                };
                let Op::Resume {
                    between, hidden, ..
                } = op.as_ref()
                else {
                    panic!("missing reinstallation")
                };
                let guards = match entrance.as_ref().filter(|e| e.opens(left)) {
                    Some(e) => {
                        left.pop();
                        &e.passage.outside
                    }
                    None => between,
                };
                format!(".shallow {hidden:?} {}", resume(guards))
            }
            _ => ".idle".into(),
        }
    }
}

fn resume(between: &[Intervening]) -> String {
    let guards: Vec<_> = between.iter().map(|x| (x.handler, &x.scopes)).collect();
    format!("(.resume {guards:?})")
}

pub(in super::super) struct Search {
    ids: Ids,
    initial: Vec<usize>,
    inputs: String,
    origin: String,
    parent: u64,
    visits: Vec<String>,
    active: Vec<bool>,
    cuts: Cuts,
    probes: String,
}

impl Search {
    pub(in super::super) fn capture(q: &Send, cells: &[Slot]) -> Option<Rc<[Rc<Closure>]>> {
        REPORT.with_borrow(Option::is_some).then(|| {
            q.installations
                .iter()
                .map(|&(_, index, _)| {
                    let Slot::Closure(c) = &cells[index] else {
                        panic!("missing installation")
                    };
                    c.clone()
                })
                .collect()
        })
    }

    pub(in super::super) fn begin(
        stack: &Stack<Frame>,
        q: &Send,
        r: &Request,
        steps: &[Step],
        start: usize,
    ) -> Option<Self> {
        REPORT.with_borrow(Option::is_some).then(|| {
            let mut ids = Ids::default();
            let sources = ids.sources(q, r.sources.as_deref().unwrap());
            let initial = ids.state(r);
            // Saved stores the last skipped head first. A rejected clause
            // itself is at the cursor in heads, not in the saved prefix.
            let mut left = Vec::new();
            let skipped: Vec<_> = r.above.iter().map(Window::first).collect();
            let prior: Vec<_> = skipped
                .into_iter()
                .rev()
                .map(|frame| {
                    let mode = ids.mode(q, &mut left, frame, steps);
                    format!("⟨{}, {mode}⟩", frame.owner)
                })
                .collect();
            let heads: Vec<_> = stack
                .delimiters()
                .map(|frame| {
                    let mode = ids.mode(q, &mut left, frame, steps);
                    format!("⟨{}, {mode}⟩", frame.owner)
                })
                .collect();
            let inputs = format!(
                "{sources} [{}] {} {:?} {:?} {initial} {start} [{}]",
                prior.join(", "),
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
                origin: format!(
                    "{} {:?}",
                    q.origin.as_deref().expect("missing send inputs"),
                    q.installations,
                ),
                parent: q.installations.first().map_or(0, |x| x.2),
                visits: vec![],
                active: vec![],
                cuts: Cuts::begin(stack, &r.above),
                probes: super::weights::samples(stack, q, r, steps, start),
            }
        })
    }

    pub(in super::super) fn visit(&mut self, window: &Window<Frame>, r: &Request) {
        self.cuts.visit(window);
        let frame = window.first();
        // Read the actual cut window independently of the input snapshot.
        // Recursive activations can share the same owner.
        self.active.push(matches!(frame.mode, Mode::Active(_)));
        self.visits
            .push(format!("({}, {})", frame.owner, self.ids.state(r)));
    }

    pub(in super::super) fn finish(
        self,
        hit: Option<(usize, usize, usize)>,
        saved: &Saved<Frame>,
        outside: &Stack<Frame>,
    ) -> Rc<Origin> {
        REPORT.with_borrow_mut(|r| {
            let lines = r.as_mut().unwrap();
            lines.cover("dispatch hit", hit.is_some());
            lines.cover("dispatch end", hit.is_none());
            lines.cover(
                "visible recursive caller",
                hit.is_some_and(|(id, _, _)| self.initial.contains(&id)),
            );
            let answer = hit.map_or_else(|| "none".into(), |tuple| format!("some {tuple:?}"));
            lines.cover(
                "dispatch mixed visits",
                self.active.contains(&true) && self.active.contains(&false),
            );
            lines.cover(
                "dispatch skipped active",
                hit.is_some() && self.active.iter().filter(|&&a| a).count() > 1,
            );
            let request = format!("{} ([{}], {answer})", self.inputs, self.visits.join(", "));
            let input = format!("{} {request} {:?} {}", self.origin, self.active, self.probes);
            let request = format!("{} {request}", self.parent);
            lines.insert(format!("Yulang.MeasuredRequest.checkAfter {request} = true"));
            lines.insert(format!(
                "Yulang.UnifiedInference.SequentialExecution.Windows.Bridge.checkVisits {request} {:?} = true",
                self.active
            ));
            self.cuts.finish(lines, input, saved, outside)
        })
    }
}

/// A move has a static edge and observable identity relations. Only the
/// latter come from execution. Never serialize an address or a slot value.
#[derive(Clone)]
pub(crate) struct SelectTrace {
    pub(crate) group: Rc<str>,
    pub(crate) index: usize,
}

impl SelectTrace {
    pub(in super::super) fn sample(
        &self,
        current: &Rc<Closure>,
        result: &Rc<Closure>,
        expected_tail: Option<*const ()>,
    ) {
        REPORT.with_borrow_mut(|report| {
            let Some(report) = report else { return };
            let mut ids = Ids::default();
            let from = ids.id(current);
            let to = ids.id(result);
            let window = ids.stamp(expected_tail);
            let link = if Rc::ptr_eq(current, result) {
                "none".into()
            } else {
                let (previous, grant, stamp) = result.transfer().expect("missing transfer");
                format!(
                    "some ({}, {}, {})",
                    ids.id(previous),
                    permission(grant),
                    ids.stamp(stamp)
                )
            };
            report.cover("transfer reuse", from == to);
            report.cover("transfer allocation", from != to);
            report.cover("transfer stamp", from != to && expected_tail.is_some());
            report.project(
                &self.group,
                format!(
                    "⟨{}, {}, {}, {from}, {to}, {window}, {link}⟩",
                    self.index,
                    current.tag(),
                    result.tag()
                ),
            );
        });
    }
}
