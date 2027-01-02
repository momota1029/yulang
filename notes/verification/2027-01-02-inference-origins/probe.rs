//! Observers only. In particular, a failed cut still takes the ordinary solve path.
use super::*;
use std::time::Instant;

thread_local! {
    static MODE: String = std::env::var("YU_ORIGIN").unwrap_or_default();
    static RUN: RefCell<Option<Run>> = const {RefCell::new(None)};
    static ACTIVE: Cell<bool> = const {Cell::new(false)};
}

struct Run {
    step: usize,
    started: Instant,
    solving: Option<Instant>,
    visits: usize,
    times: Vec<(usize, u128)>,
    detail: Option<Detail>,
}

struct Detail {
    index: Rc<Index>,
    slots: Map<*const Slot, usize>,
    book: Option<Rc<Book>>,
    // Indices into the old immutable answer list. Never install these in a Slot.
    hypothetical: Map<*const Slot, usize>,
    pending: Option<usize>,
}

fn place(d: &Driver<'_>, n: &Node) -> String {
    let link = d.link.unwrap();
    let root = n.ancestors().last().unwrap();
    let module = match link.source_of(n) {
        Some(None) => "entry",
        _ => link.documentation_program(&root).map_or("?", |m| m.file()),
    };
    format!(
        "{} {} {}",
        module,
        u32::from(n.text_range().start()),
        u32::from(n.text_range().end())
    )
}

pub(super) struct End;
pub(super) fn begin(
    d: &Driver<'_>,
    group: &[Rc<Definition>],
    index: &Rc<Index>,
    step: usize,
    book: Option<&Rc<Book>>,
    mask: usize,
) -> Option<End> {
    if !MODE.with(|m| m == "trace" || (m == "clock" && mask == 23)) {
        return None;
    }
    let detail = MODE.with(|m| m == "trace").then(|| {
        eprintln!(
            "op start {step} {} {mask} {}",
            book.is_some() as u8,
            group.len()
        );
        let old = book
            .and_then(|b| Some(&b.tables.as_ref()?.origins[..b.get(step)?.end.origins]))
            .unwrap_or_default();
        for (i, t @ (k, n, label)) in d.stored.study_origins.iter().enumerate() {
            let same = old.get(i).map_or(0, |p| {
                bits(&[
                    p == t,
                    p.0 == *k,
                    p.2 == *label,
                    p.1.text_range() == n.text_range(),
                    p.1 == *n && p.1.kind() == n.kind()
                        || (p.1.kind() == n.kind()
                            && p.1.text().to_string() == n.text().to_string()),
                    p.1.ancestors().last() == n.ancestors().last(),
                ])
            });
            eprintln!("op origin {i} {k} {} {same} {label:?}", place(d, n));
        }
        d.weak.probe_paths();
        Detail {
            index: index.clone(),
            book: if mask == 23 { book.cloned() } else { None },
            hypothetical: Map::default(),
            pending: None,
            slots: group
                .iter()
                .enumerate()
                .map(|(i, f)| (std::ptr::from_ref(&f.inferred), i))
                .collect(),
        }
    });
    let times = Vec::with_capacity(group.len());
    let now = Instant::now();
    let run = Run {
        step,
        started: now,
        solving: None,
        visits: 0,
        times,
        detail,
    };
    assert!(RUN.replace(Some(run)).is_none());
    Some(End)
}

impl Drop for End {
    fn drop(&mut self) {
        let now = Instant::now();
        ACTIVE.set(false);
        let r = RUN.take().unwrap();
        if r.detail.is_some() {
            eprintln!("op end {}", r.visits);
        } else {
            assert!(r.solving.is_none());
            eprintln!(
                "cost {} {} {:?}",
                r.step,
                now.duration_since(r.started).as_nanos(),
                r.times
            );
        }
    }
}

pub(in super::super::super) fn active() -> bool {
    ACTIVE.get()
}

fn roots(prefix: &str, s: &Scheme) {
    if let Some(k) = s.stored {
        eprintln!("op {prefix}-stored {k}");
    }
    if let Some(c) = &s.captures {
        c.probe_roots(prefix);
    }
}

pub(super) fn slot(slot: &Slot, v: Option<&Arc<Scheme>>) {
    if !active() {
        return;
    }
    RUN.with_borrow(|r| {
        let detail = r.as_ref().unwrap().detail.as_ref().unwrap();
        let index = detail
            .slots
            .get(&std::ptr::from_ref(slot))
            .map_or(-1, |&i| i as isize);
        eprintln!("op read {index} {}", v.is_some() as u8);
        if let Some(s) = v {
            roots("input", s);
        }
    })
}

pub(in super::super::super) fn lookup(k: &Key, s: Option<&Arc<Scheme>>) {
    if !active() {
        return;
    }
    let hit = s.is_some() as u8;
    match k {
        Key::Name(n) => eprintln!("op lookup {hit} {n:?}"),
        Key::Binding(k) => eprintln!("op binding {hit} {k}"),
    }
    if let Some(s) = s {
        roots("lookup", s);
    }
}

pub(in super::super::super) fn share(kind: &str, (key, slot): (usize, usize)) {
    if active() {
        eprintln!("op {kind} {key} {slot}");
    }
}
pub(in super::super::super) fn cell(
    d: &Driver<'_>,
    origin: &Node,
    projected: bool,
    slot: Option<(usize, usize)>,
) {
    eprintln!(
        "op cell {} {} {}",
        slot.is_some() as u8,
        projected as u8,
        place(d, origin)
    );
    if let Some(slot) = slot {
        share("item", slot);
    }
}

// Assess independent preconditions at the real pre-solve state. In particular,
// when an earlier answer was recomputed, its allocation may have changed.
fn projected<'a>(
    slot: &'a Slot,
    answers: &'a [(usize, Answer)],
    map: &Map<*const Slot, usize>,
) -> Option<&'a Arc<Scheme>> {
    let actual = slot.0.get()?;
    match map.get(&std::ptr::from_ref(slot)) {
        Some(&pos) => answers[pos].1.changes.headers[0].scheme.as_ref(),
        None => Some(actual),
    }
}

impl Detail {
    fn inspect(&mut self, d: &Driver<'_>, f: &Rc<Definition>, s: &Schedule, step: usize, i: usize) {
        let Some(b) = &self.book else { return };
        let Some(log) = b.get(step).map(|x| &x.answers) else {
            return;
        };
        let a = log.items();
        let Ok(pos) = a.binary_search_by_key(&i, |x| x.0) else {
            return;
        };
        let answers = a;
        let a = &answers[pos].1;
        let p = &a.changes;
        for s in local_schemes(&p.plans) {
            roots("local", s);
        }
        let mut external = 0;
        let mut internal = 0;
        let mut residual = 0;
        let mut unknown = 0;
        for read in &a.seen.reads {
            let Some(target) = read
                .body
                .as_ref()
                .and_then(|n| self.index.declarations.get(n))
            else {
                unknown += 1;
                continue;
            };
            let slot = &target.inferred;
            let hypothetical = projected(slot, answers, &self.hypothetical);
            match (hypothetical, &read.old) {
                (None, None) => (),
                (Some(s), Some(w)) if std::ptr::eq(Arc::as_ptr(s), w.as_ptr()) => (),
                _ => residual += 1,
            }
            match (slot.0.get(), &read.old) {
                (None, None) => (),
                (Some(s), Some(w)) if std::ptr::eq(Arc::as_ptr(s), w.as_ptr()) => (),
                _ if self.slots.contains_key(&std::ptr::from_ref(slot)) => internal += 1,
                _ => external += 1,
            }
        }
        let owners = p
            .headers
            .iter()
            .filter_map(|h| h.scheme.as_ref())
            .chain(local_schemes(&p.plans));
        let inputs = a.seen.reads.iter().filter_map(|r| {
            self.index
                .declarations
                .get(r.body.as_ref()?)?
                .inferred
                .0
                .get()
        });
        let failures = bits(&[
            signals(s) != a.initial,
            !p.matches(std::slice::from_ref(f)) || f.inferred.0.get().is_some(),
            !prefix::frontier::exact(
                &d.decisions.reference_keys,
                &b.tables.as_ref().unwrap().keys,
                a.assigned,
                a.limit,
            ),
            a.seen
                .stored
                .iter()
                .any(|(k, v)| describe(d.stored.study_value(k)) != *v),
            !graph::representations::study_calls(owners.clone(), inputs, &p.plans),
        ]);
        let projected_inputs = a.seen.reads.iter().filter_map(|r| {
            let f = self.index.declarations.get(r.body.as_ref()?)?;
            projected(&f.inferred, answers, &self.hypothetical)
        });
        let calls = graph::representations::study_calls(owners, projected_inputs, &p.plans);
        if a.eligible && failures & 15 == 0 && unknown == 0 && residual == 0 && calls {
            assert!(self.pending.replace(pos).is_none());
        }
        eprintln!(
            "op prior {} {failures} {unknown} {external} {internal} {residual} {}",
            a.eligible as u8, calls as u8
        );
    }
}

pub(in super::super::super) fn enter(
    d: &Driver<'_>,
    group: &[Rc<Definition>],
    component: &[usize],
    s: &Schedule,
) -> bool {
    RUN.with_borrow_mut(|r| {
        let Some(r) = r else { return false };
        if r.solving.is_some() {
            return false;
        }
        let [owner] = component else {
            if r.detail.is_some() {
                eprintln!("op multi {}", component.len());
            }
            return false;
        };
        if let Some(detail) = &mut r.detail {
            let f = &group[*owner];
            eprintln!("op visit {} {owner} {}", r.visits, place(d, &f.body));
            detail.inspect(d, f, s, r.step, r.visits);
            ACTIVE.set(true);
        }
        r.visits += 1;
        r.solving = Some(Instant::now());
        true
    })
}

pub(in super::super::super) fn leave(group: &[Rc<Definition>], component: &[usize]) {
    let now = Instant::now();
    ACTIVE.set(false);
    RUN.with_borrow_mut(|r| {
        let r = r.as_mut().unwrap();
        let start = r.solving.take().unwrap();
        if let Some(detail) = &mut r.detail {
            let slot = &group[component[0]].inferred;
            let v = slot.0.get();
            if let Some(pos) = detail.pending.take() {
                assert!(v.is_some());
                assert!(
                    detail
                        .hypothetical
                        .insert(std::ptr::from_ref(slot), pos)
                        .is_none()
                );
            }
            if let Some(s) = v {
                roots("output", s);
            }
            eprintln!("op finish {}", v.is_some() as u8);
        } else {
            r.times
                .push((component[0], now.duration_since(start).as_nanos()));
        }
    });
}
