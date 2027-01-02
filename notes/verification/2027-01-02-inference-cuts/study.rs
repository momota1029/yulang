//! Archive-only comparison on fixed inputs. Records never leave a thread or
//! the Saved prefix. No initializers or final checks are suppressed.
use super::*;
use rustc_hash::FxHashMap as Map;
use std::cell::{Cell, RefCell};
use std::sync::Weak;

thread_local! {
    static MODE: String = std::env::var("YU_CUT").unwrap_or_default();
    static TRACE: bool = std::env::var_os("YU_CUT_LOG").is_some();
    static FRAME: RefCell<Option<Frame>> = const {RefCell::new(None)};
    static READING: Cell<bool> = const {Cell::new(false)};
}

fn audit() -> bool {
    MODE.with(|x| x == "audit")
}
fn enabled() -> bool {
    MODE.with(|x| matches!(x.as_str(), "audit" | "guard"))
}
fn trace() -> bool {
    TRACE.with(|v| *v)
}

#[derive(Default)]
pub(in super::super::super) struct Slot(std::cell::OnceCell<Arc<Scheme>>);
impl Slot {
    pub(in super::super::super) fn set(&self, s: Arc<Scheme>) -> Result<(), Arc<Scheme>> {
        self.0.set(s)
    }
    pub(in super::super::super) fn get(&self) -> Option<&Arc<Scheme>> {
        let value = self.0.get();
        if READING.get() {
            FRAME.with_borrow_mut(|frame| {
                let frame = frame.as_mut().unwrap();
                let id = frame
                    .index
                    .addresses
                    .get(&std::ptr::from_ref(self))
                    .cloned();
                frame.current.reads.push(Read {
                    body: id,
                    old: value.map(Arc::downgrade),
                    description: audit().then(|| format!("{value:?}")),
                });
            });
        }
        value
    }
}

#[derive(Default, Clone)]
struct Index {
    addresses: Map<*const Slot, Node>,
    declarations: Map<Node, Rc<Definition>>,
}
impl Index {
    fn register(&mut self, f: &Rc<Definition>) {
        self.addresses.insert(&f.inferred, f.body.clone());
        self.declarations.insert(f.body.clone(), f.clone());
    }
}

#[derive(PartialEq, Eq, Clone, Hash)]
pub(in super::super) enum Key {
    Name(String),
    Binding(usize),
}

fn describe(value: Option<&Arc<Scheme>>) -> Option<String> {
    value.map(|s| format!("{s:?}"))
}

pub(in super::super) fn stored(key: impl FnOnce() -> Key, value: Option<&Arc<Scheme>>) {
    if READING.get() {
        FRAME.with_borrow_mut(|frame| {
            frame
                .as_mut()
                .unwrap()
                .current
                .stored
                .entry(key())
                .or_insert_with(|| describe(value));
        });
    }
}

struct Read {
    body: Option<Node>,
    old: Option<Weak<Scheme>>,
    description: Option<String>,
}

#[derive(Default)]
struct Observations {
    reads: Vec<Read>,
    stored: Map<Key, Option<String>>,
    plans: Option<Decisions>,
}

pub(in super::super) fn recording() -> bool {
    READING.get()
}
pub(in super::super) fn plans(d: Decisions) {
    FRAME.with_borrow_mut(|frame| {
        assert!(frame.as_mut().unwrap().current.plans.replace(d).is_none());
    });
}

struct Answer {
    seen: Observations,
    changes: Published,
    eligible: bool,
    captures: bool,
    assigned: usize,
    initial: Option<Signals>,
    plain: bool,
}

#[derive(Default)]
pub(super) struct Session {
    index: Rc<Index>,
    step: usize,
    staged: Vec<Step>,
    stopped: bool,
}
pub(super) type History = RefCell<Option<Rc<Vec<Step>>>>;

pub(super) struct Step {
    cut: Option<usize>,
    group: Vec<(Node, Option<usize>, bool)>,
    refs: Vec<Node>,
    origins: Vec<(usize, Node, String)>,
    flags: [bool; 3],
    answers: Vec<Option<Answer>>,
}

struct Frame {
    index: Rc<Index>,
    previous: Option<Rc<Vec<Step>>>,
    number: usize,
    step: Step,
    current: Observations,
    before: usize,
    initial: Option<Signals>,
    accept: bool,
    active: bool,
}

impl Session {
    pub(super) fn register(&mut self, d: &Driver<'_>, group: &[Rc<Definition>]) {
        if !enabled() {
            return;
        }
        let index = Rc::make_mut(&mut self.index);
        for f in group
            .iter()
            .chain(d.methods.values())
            .chain(d.globals.names.values().filter_map(Data::row_definition))
        {
            index.register(f);
        }
    }

    pub(super) fn publish(self, history: &History) {
        if !self.staged.is_empty() && history.borrow().is_none() {
            history.replace(Some(Rc::new(self.staged)));
        }
    }

    pub(super) fn check(
        &mut self,
        history: &History,
        d: &mut Driver<'_>,
        group: &[Rc<Definition>],
        waits: Option<&mut LinkedWaits>,
        cut: Option<usize>,
    ) -> Check<()> {
        if self.stopped || !enabled() || group.is_empty() {
            return d.infer_linked_rows(group, waits);
        }
        let link = d.link.unwrap();
        if FRAME.with_borrow(|f| f.is_some())
            || group.iter().any(|f| !link.in_bundled_program(&f.body))
        {
            self.stopped = true;
            if trace() {
                eprintln!("skip {}", group.len());
            }
            return d.infer_linked_rows(group, waits);
        }
        let mut refs: Vec<_> = d
            .decisions
            .reference_keys
            .borrow()
            .iter()
            .map(|(n, v)| (u64::MAX - *v, n.clone()))
            .collect();
        refs.sort_unstable_by_key(|x| x.0);
        assert!(refs.iter().enumerate().all(|(i, (n, _))| i as u64 == *n));
        let step = Step {
            cut,
            group: group
                .iter()
                .map(|f| (f.body.clone(), f.position, f.recursive.get()))
                .collect(),
            refs: refs.into_iter().map(|(_, n)| n).collect(),
            origins: d.stored.study_origins.clone(),
            flags: [d.stored.active(), waits.is_some(), !d.sleeping.is_empty()],
            answers: Vec::new(),
        };
        let previous = history.borrow().clone();
        let prior = previous.as_ref().and_then(|p| p.get(self.step));
        let checks = prior.map(|p| {
            [
                p.cut == step.cut,
                p.group == step.group,
                p.refs == step.refs,
                p.origins == step.origins,
                p.flags == step.flags,
            ]
        });
        let accept = checks.is_some_and(|xs| xs.into_iter().all(|x| x));
        if trace() {
            eprintln!(
                "cut {} {} {} {} {} {} {}",
                self.step,
                cut.map_or(-1, |c| c as isize),
                group.len(),
                step.refs.len(),
                step.origins.len(),
                previous.is_some() as u8,
                checks.map_or(0, |xs| bits(&xs))
            );
        }
        if previous.is_some() && !accept {
            if trace()
                && let Some(old) = prior
            {
                let id = old
                    .origins
                    .iter()
                    .zip(&step.origins)
                    .take_while(|(a, b)| a == b)
                    .count();
                eprintln!(
                    "different {} {} {}",
                    id,
                    old.origins.len(),
                    step.origins.len()
                );
            }
            self.stopped = true;
            return d.infer_linked_rows(group, waits);
        }
        let record = previous.is_none();
        FRAME.set(Some(Frame {
            index: self.index.clone(),
            previous,
            number: self.step,
            step,
            current: Observations::default(),
            before: 0,
            initial: None,
            accept,
            active: false,
        }));
        let outcome = d.infer_linked_rows(group, waits);
        READING.set(false);
        let frame = FRAME.take().unwrap();
        if let Some(prev) = &frame.previous {
            if prev[frame.number].answers.len() != frame.step.answers.len() {
                self.stopped = true;
            }
        }
        if record {
            self.staged.push(frame.step);
        }
        self.step += 1;
        outcome
    }
}

fn bits(xs: &[bool]) -> usize {
    xs.iter().enumerate().map(|(i, b)| (*b as usize) << i).sum()
}

impl Frame {
    fn old(&self) -> Option<&Answer> {
        self.previous
            .as_ref()?
            .get(self.number)?
            .answers
            .get(self.step.answers.len())?
            .as_ref()
    }
}

// Waiting and changed may already be set by an earlier, unrelated
// component. Reject any new deferral or mutation during this candidate.
type Signals = (bool, bool);
fn signals(s: &Schedule) -> Option<Signals> {
    (!s.requested
        && s.invalid.is_none()
        && s.missing.is_none()
        && s.frozen.is_empty()
        && s.reentry.is_none()
        && s.preview.is_none()
        && s.discover.is_none()
        && s.observed.is_none()
        && s.delayed.is_none()
        && s.imported.is_none()
        && matches!(s.blocker, retry::Missing::None))
    .then_some((s.changed, s.waiting))
}

impl Answer {
    fn guard(
        &self,
        frame: &Frame,
        d: &Driver<'_>,
        f: &Rc<Definition>,
        schedule: &Schedule,
    ) -> usize {
        if !self.eligible || signals(schedule) != self.initial || !frame.accept {
            return 1;
        }
        if !self.changes.matches(std::slice::from_ref(f)) || f.inferred.get().is_some() {
            return 2;
        }
        if d.decisions.reference_keys.borrow().len() != self.assigned {
            return 3;
        }
        for read in &self.seen.reads {
            let Some(target) = read
                .body
                .as_ref()
                .and_then(|key| frame.index.declarations.get(key))
            else {
                return 4;
            };
            match (target.inferred.get(), &read.old) {
                (None, None) => (),
                (Some(a), Some(b)) if std::ptr::eq(Arc::as_ptr(a), b.as_ptr()) => (),
                _ => return 5,
            }
        }
        for (k, v) in &self.seen.stored {
            if describe(d.stored.study_value(k)) != *v {
                return 6;
            }
        }
        let p = &self.changes;
        let owners = p
            .headers
            .iter()
            .filter_map(|h| h.scheme.as_ref())
            .chain(local_schemes(&p.plans));
        let inputs = self.seen.reads.iter().filter_map(|r| {
            frame
                .index
                .declarations
                .get(r.body.as_ref()?)?
                .inferred
                .get()
        });
        if !graph::representations::study_calls(owners, inputs, &p.plans) {
            return 7;
        }
        0
    }
}

pub(in super::super) fn enter(
    d: &mut Driver<'_>,
    group: &[Rc<Definition>],
    component: &[usize],
    schedule: &Schedule,
) -> bool {
    assert!(!READING.get(), "nested study");
    FRAME.with_borrow_mut(|frame| {
        let Some(frame) = frame else { return false };
        let [i] = component else { return false };
        let f = &group[*i];
        let prior = frame.old();
        let reason = prior.map_or(8, |a| a.guard(frame, d, f, schedule));
        if trace() && prior.is_some() {
            let span = f.body.text_range();
            let file = d
                .link
                .unwrap()
                .documentation_program(&f.body.ancestors().last().unwrap())
                .map_or("-", |m| m.file());
            eprintln!(
                "guard {} {} {file} {} {} {}",
                reason,
                prior.unwrap().captures as u8,
                u32::from(span.start()),
                u32::from(span.end()),
                bits(&[schedule.changed, schedule.waiting])
            );
        }
        if reason == 0 && !audit() {
            let p = &prior.unwrap().changes;
            let s = p.headers[0].scheme.as_ref().unwrap();
            d.decisions.copy_sites(&p.plans, |_| true);
            d.stored.note(s);
            assert!(f.inferred.set(s.clone()).is_ok());
            frame.step.answers.push(None);
            return true;
        }
        if frame.previous.is_some() && !audit() {
            // A miss in a replaying pass will not replace the original history.
            frame.step.answers.push(None);
            return false;
        }
        frame.initial = signals(schedule);
        frame.before = d.decisions.reference_keys.borrow().len();
        frame.active = true;
        READING.set(true);
        false
    })
}

pub(in super::super) fn leave(
    d: &Driver<'_>,
    group: &[Rc<Definition>],
    component: &[usize],
    schedule: &Schedule,
) {
    if !READING.replace(false) {
        return;
    }
    FRAME.with_borrow_mut(|frame| {
        let frame = frame.as_mut().unwrap();
        assert!(std::mem::take(&mut frame.active));
        let f = &group[component[0]];
        let mut seen = std::mem::take(&mut frame.current);
        let answer = if let (Some(s), Some(plans)) = (f.inferred.get(), seen.plans.take()) {
            let mut known = 0;
            let mut missing = 0;
            if let Some(c) = &s.captures {
                let (k, m) = c.study_count(&d.stored.study_origins);
                known = k;
                missing = m;
            }
            let captures = s.captures.is_some();
            let eligible = frame.initial.is_some()
                && frame.initial == signals(schedule)
                && !d.missed_slot.get()
                && !f.recursive.get()
                && f.receiver.is_none()
                && f.local_loop.is_none()
                && f.clauses.is_empty()
                && s.saved.is_none()
                && s.stored.is_none()
                && s.weak_names.is_empty()
                && missing == 0
                && frame.before == d.decisions.reference_keys.borrow().len();
            if trace() {
                eprintln!(
                    "safe {} {} {}",
                    schedule.independent() as u8,
                    eligible as u8,
                    bits(&[schedule.changed, schedule.waiting])
                );
            }
            let headers = vec![Header {
                body: f.body.clone(),
                position: f.position,
                entry: f.entry,
                initial: f.recursive.get(),
                recursive: f.recursive.get(),
                scheme: Some(s.clone()),
            }];
            let changes = Published {
                live_calls: live_calls(&headers, &plans),
                headers,
                plans,
                waits: Default::default(),
            };
            if trace() {
                let link = d.link.unwrap();
                let file = link
                    .documentation_program(&f.body.ancestors().last().unwrap())
                    .map_or("-", |m| m.file());
                eprintln!(
                    "job {file} {} {} {} {} {} {} {} {} {} {} {}",
                    u32::from(f.body.text_range().start()),
                    u32::from(f.body.text_range().end()),
                    captures as u8,
                    eligible as u8,
                    known,
                    missing,
                    seen.reads.len(),
                    seen.reads.iter().filter(|r| r.body.is_none()).count(),
                    seen.reads.iter().filter(|r| r.old.is_none()).count(),
                    seen.stored.len(),
                    seen.stored.values().filter(|v| v.is_some()).count()
                );
            }
            Some(Answer {
                seen,
                changes,
                eligible,
                captures,
                assigned: frame.before,
                initial: frame.initial,
                plain: schedule.independent(),
            })
        } else {
            None
        };
        if audit()
            && let (Some(old), Some(current)) = (frame.old(), &answer)
        {
            compare(old, current);
        }
        frame.step.answers.push(answer);
    });
}

// Check actual site keys and payloads after both ordinary solves. The test
// refuses to count unhandled decision families as having matched.
fn sites(d: &Decisions) -> Option<Map<(&'static str, Node), Vec<u8>>> {
    let mut result = Map::default();
    let Decisions {
        construction_casts,
        result_members,
        local_groups,
        call_plans,
        field_checks,
        reference_checks,
        enum_lists,
        top_lists,
        top_cells,
        binding_arrows,
        float_cells,
        column_plans,
        buffered_plans,
        method_plans,
        representations,
        fixed_roles,
        representation_calls,
        display_plans,
        keyed_plans,
        operand_plans,
        callback_inputs,
        receiver_plans,
        reference_keys,
        numbers,
        lambdas,
    } = d;
    macro_rules! empty { ($($k:ident),*)=>{ $(if !$k.is_empty() {return None;})* }; }
    empty!(
        construction_casts,
        result_members,
        field_checks,
        reference_checks,
        enum_lists,
        top_lists,
        top_cells,
        binding_arrows,
        buffered_plans,
        method_plans,
        fixed_roles,
        display_plans,
        operand_plans,
        callback_inputs,
        receiver_plans,
        lambdas
    );
    if !reference_keys.borrow().is_empty() {
        return None;
    }
    macro_rules! table { ($($k:ident),*)=>{ $(for (site,v) in $k {
        result.insert((stringify!($k),site.clone()),postcard::to_stdvec(v).ok()?);
    })* }; }
    table!(call_plans, representations, float_cells, numbers);
    for (site, v) in column_plans {
        let bytes = match v {
            ColumnPlan::Mapper(m, o) => postcard::to_stdvec(&(
                true,
                m,
                o.iter().collect::<std::collections::BTreeMap<_, _>>(),
            ))
            .ok()?,
            other => postcard::to_stdvec(&(false, other)).ok()?,
        };
        result.insert(("column", site.clone()), bytes);
    }
    for site in keyed_plans {
        result.insert(("key", site.clone()), Vec::new());
    }
    for (site, v) in representation_calls {
        result.insert(("arguments", site.clone()), v.study_view().into_bytes());
    }
    for (site, g) in local_groups {
        let mut items = Vec::new();
        for (_, v) in &g.functions {
            let f = v.row_definition()?;
            items.push(format!(
                "{:?} {:?} {:?} {:?} {:?}",
                f.body.text_range(),
                f.position,
                f.recursive.get(),
                f.inferred.get(),
                f.lifted.get()
            ));
        }
        result.insert(("locals", site.clone()), postcard::to_stdvec(&items).ok()?);
    }
    Some(result)
}

fn compare(old: &Answer, now: &Answer) {
    let (a, b) = (&old.seen, &now.seen);
    let inputs = a.reads.len() == b.reads.len()
        && a.reads
            .iter()
            .zip(&b.reads)
            .all(|(x, y)| x.body.is_some() && x.body == y.body && x.description == y.description);
    let (p, q) = (&old.changes, &now.changes);
    let s = p.headers[0].scheme.as_ref().unwrap();
    let t = q.headers[0].scheme.as_ref().unwrap();
    let (left, right) = (sites(&p.plans), sites(&q.plans));
    let equality = [
        p.headers[0].body == q.headers[0].body,
        inputs,
        a.stored == b.stored,
        format!("{:?}", s.captures) == format!("{:?}", t.captures),
        format!("{s:?}") == format!("{t:?}"),
        left.is_some() && left == right,
        old.plain == now.plain,
    ];
    if !equality[4] {
        let (a, b) = (format!("{s:?}"), format!("{t:?}"));
        let at = a.bytes().zip(b.bytes()).take_while(|(x, y)| x == y).count();
        let extract = |x: &str| {
            x.chars()
                .skip(at.saturating_sub(42))
                .take(90)
                .collect::<String>()
                .replace(char::is_whitespace, "_")
        };
        eprintln!("difference {} {} {}", at, extract(&a), extract(&b));
    }
    eprintln!(
        "compare {} {} {} {} {}",
        now.captures as u8,
        bits(&equality),
        left.is_some() as u8,
        now.assigned,
        now.eligible as u8
    );
}
