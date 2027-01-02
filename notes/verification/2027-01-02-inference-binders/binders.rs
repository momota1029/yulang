use super::*;
use prefix::frontier;

thread_local! {
    static MODE: String = std::env::var("YU_BINDERS").unwrap_or_default();
}

pub(super) fn extended() -> bool {
    delta() && MODE.with(|x| matches!(x.as_str(), "extend" | "witness" | "gate"))
}
pub(super) fn witness() -> bool {
    MODE.with(|x| x == "witness")
}
pub(super) fn append() -> bool {
    extended() && !MODE.with(|x| x == "gate")
}

#[derive(Default)]
pub(super) struct Writes {
    events: Vec<(Node, u64, bool)>,
    foreign: bool,
}

pub(in super::super::super) fn bind(keys: &prefix::Keys<Node>, head: &Node) -> u64 {
    if !READING.get() || !(extended() || trace()) {
        return keys.bind(head);
    }
    let (id, fresh) = keys.observe_bind(head);
    FRAME.with_borrow_mut(|frame| {
        let frame = frame.as_mut().unwrap();
        frame.writes.foreign |= !frame.frontier.current(keys);
        frame.writes.events.push((head.clone(), id, fresh));
    });
    id
}

impl Writes {
    pub(super) fn events_len(&self) -> usize {
        self.events.len()
    }
    pub(super) fn clear(&mut self) {
        self.events.clear();
        self.foreign = false;
    }

    pub(super) fn valid(&self, frame: &Frame, d: &Driver<'_>, body: &Node, end: usize) -> bool {
        let keys = &d.decisions.reference_keys;
        let map = keys.borrow();
        let mut next = frame.before;
        let mut good = !self.foreign && frame.frontier.current(keys);
        for (head, id, fresh) in &self.events {
            let local = head.ancestors().any(|n| &n == body);
            let ordinal = u64::MAX - id;
            good &= map.get(head) == Some(id);
            if *fresh {
                good &= ordinal == next as u64 && local;
                next += 1;
            } else {
                good &= ordinal < next as u64;
            }
            if trace() {
                let span = head.text_range();
                eprintln!(
                    "binding {} {} {} {} {} {} {}",
                    frame.number,
                    frame.step.answers.len(),
                    ordinal,
                    *fresh as u8,
                    local as u8,
                    u32::from(span.start()),
                    u32::from(span.end())
                );
            }
        }
        good && next == end
    }
}

impl Answer {
    fn keys<'a>(&self, frame: &'a Frame) -> &'a [Node] {
        &frame
            .previous
            .as_ref()
            .unwrap()
            .tables
            .as_ref()
            .unwrap()
            .keys
    }

    pub(super) fn allowed(&self, frame: &Frame, d: &Driver<'_>) -> bool {
        let keys = &d.decisions.reference_keys;
        if !extended() {
            return keys.borrow().len() == self.assigned;
        }
        let saved = self.keys(frame);
        let accepted = frame
            .frontier
            .accepts(keys, saved, self.assigned, self.limit);
        if verify() {
            assert_eq!(
                accepted,
                frontier::exact(keys, saved, self.assigned, self.limit)
            );
        }
        accepted
    }

    pub(super) fn install_keys(&self, frame: &Frame, d: &Driver<'_>) {
        if !extended() {
            return;
        }
        let keys = &d.decisions.reference_keys;
        if self.limit != self.assigned {
            assert!(self.changes.plans.reference_keys.borrow().is_empty());
            assert!(
                frame
                    .frontier
                    .commit(keys, self.keys(frame), self.assigned, self.limit)
            );
        }
        if verify() {
            assert!(frontier::exact(
                keys,
                self.keys(frame),
                self.limit,
                self.limit
            ));
        }
    }

    // A separate run solves this component normally instead of restoring
    // it. Only the binder delta is tested, not equality of allocated schemes.
    pub(super) fn compare_writes(&self, frame: &Frame, d: &Driver<'_>, answer: Option<&Answer>) {
        let got = answer.expect("witness failed to publish");
        assert!(got.eligible && self.assigned == got.assigned && self.limit == got.limit);
        assert!(frontier::exact(
            &d.decisions.reference_keys,
            self.keys(frame),
            self.limit,
            self.limit
        ));
        if trace() {
            eprintln!(
                "confirmed {} {} {} {}",
                frame.number,
                frame.step.answers.len(),
                self.assigned,
                self.limit
            );
        }
    }
}
