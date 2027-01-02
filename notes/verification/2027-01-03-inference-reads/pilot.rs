//! Private archive only. Compare the same frozen plan against every later
//! check, or actually replay it in the check-only differential experiment.
use super::*;
use std::cell::Cell;

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Off,
    Compare,
    Apply,
    Count,
}
thread_local! {
    static MODE:Mode=match std::env::var("YU_READS").as_deref(){
        Ok("compare")=>Mode::Compare, Ok("apply")=>Mode::Apply,
        Ok("count")=>Mode::Count, _=>Mode::Off,
    };
    static CACHE:RefCell<Cache>=RefCell::default();
    static ACTIVE:Cell<usize>=const{Cell::new(0)};
}
type Address = (usize, *const Definition, Node, usize);
#[derive(Default)]
struct Cache {
    plans: HashMap<Address, Rc<Plan>>,
    events: Vec<suffix::Log>,
    actions: Vec<(&'static str, bool)>,
    skipped: usize,
    hidden: usize,
    next: usize,
    saved: usize,
    attempts: usize,
}
pub(in crate::effect::nominal::syntax::script) fn clear() {
    if MODE.with(|m| *m) == Mode::Off {
        return;
    }
    CACHE.set(Cache::default());
    ACTIVE.set(0);
}
pub(in crate::effect::nominal::syntax::script) fn summary() {
    if MODE.with(|m| *m) == Mode::Count {
        CACHE.with_borrow(|c| {
            eprintln!("counts {} {} {} {}", c.next, c.attempts, c.saved, c.skipped)
        })
    }
    clear();
}
pub(in crate::effect::nominal::syntax::script) fn action(name: &'static str, transit: bool) {
    if ACTIVE.get() != 0 {
        CACHE.with_borrow_mut(|c| c.actions.push((name, transit)));
    }
}
pub(super) fn event(op: &'static str, id: usize, pc: usize) {
    if ACTIVE.get() != 0 {
        CACHE.with_borrow_mut(|c| c.events.push((op, id, pc)));
    }
}

struct Trial {
    id: usize,
    addr: Address,
    entry: Entry,
    side: Side,
    b: Mark,
    at: usize,
    first: usize,
    watch: Rc<()>,
    old: Option<Rc<Plan>>,
    prediction: Option<Payload>,
    gate: u64,
}
fn begin(
    d: &Driver<'_>,
    f: &Rc<Definition>,
    local: &mut Env,
    site: &Node,
    bound: &apply::BoundAt,
) -> Option<Trial> {
    let timer = (MODE.with(|m| *m) == Mode::Compare).then(Instant::now);
    let id = CACHE.with_borrow_mut(|c| {
        c.next += 1;
        if c.hidden > 0 { 0 } else { c.next }
    });
    if id == 0
        || f.params.len() != 1
        || local.names.len() != 1
        || !matches!(
            local.names.values().next(),
            Some(Data::Scalar(_, Expr::Read(_)))
        )
    {
        return None;
    }
    let entry = Entry::read(d, f, local, site, bound).ok()?;
    let addr = (
        d.calls.as_ref()?.serial,
        Rc::as_ptr(f),
        site.clone(),
        d.depth as usize,
    );
    let (old, at, first) = CACHE.with_borrow_mut(|c| {
        c.attempts += 1;
        (c.plans.get(&addr).cloned(), c.events.len(), c.actions.len())
    });
    let prediction = old.as_ref().and_then(|p| {
        if !Rc::ptr_eq(f, &p.entry.owner) || p.entry.delta != entry.delta {
            return None;
        }
        p.predict(&entry, d.cells.len(), d.steps.len()).ok()
    });
    let mut env = Ambient::default();
    if let Input::Slot(i) = &entry.args[0].2 {
        env.slots.insert(*i, Vec::new());
    }
    let b = Mark {
        shared_start: 0,
        scratch_pool: Vec::new(),
        scratch_plan: Default::default(),
        env,
        cell: d.cells.len(),
        pc: d.steps.len(),
        ties: d.weak.ties.len(),
        repl: d.weak.replacements.len(),
        roots: d.list_roots.len(),
        links: d.list_links.len(),
        edges: d.flow_count(),
        sends: d.effects.pending(),
        labels: d.labels.len(),
        refs: d.next_cell,
        casts: 0,
        first: 0,
        exits: 0,
        side: d.relocation_side(),
    };
    let watch = Rc::new(());
    local.visible.watching(watch.clone());
    ACTIVE.set(ACTIVE.get() + 1);
    if prediction.is_some() {
        CACHE.with_borrow_mut(|c| {
            c.hidden += 1;
            c.skipped += 1;
        });
    }
    Some(Trial {
        id,
        addr,
        entry,
        side: snapshot(d),
        b,
        at,
        first,
        watch,
        old,
        prediction,
        gate: timer.map_or(0, |x| x.elapsed().as_nanos() as u64),
    })
}

fn capture(
    d: &Driver<'_>,
    v: &Check<Data>,
    t: &Trial,
    c: &Cache,
) -> Test<(suffix::Checked, Payload, Vec<Atom>)> {
    let b = &t.b;
    if let Some(&(name, _)) = c.actions[t.first..].iter().find(|(_, pass)| !pass) {
        return Err(name);
    }
    if Rc::strong_count(&t.watch) > 1 {
        return Err("escape");
    }
    let v = v.as_ref().map_err(|_| "diagnostic")?;
    if !matches!(v, Data::Scalar(..) | Data::Inferred(..)) {
        return Err("output");
    }
    if d.labels.len() <= b.labels {
        return Err("flat");
    }
    if snapshot(d) != t.side
        || b.side != d.relocation_side()
        || d.effects.pending() != b.sends
        || d.next_cell != b.refs
    {
        return Err("state");
    }
    if !(b.cell..=b.cell + 256).contains(&d.cells.len())
        || !(b.pc..=b.pc + 512).contains(&d.steps.len())
    {
        return Err("size");
    }
    let labels = suffix::check(d, b, &c.events[t.at..])?;
    let mut atoms = Vec::new();
    Encode { out: &mut atoms }.region(d, b, v)?;
    let payload = Payload::inspect(d, b, &atoms, v)?;
    Ok((labels, payload, atoms))
}

fn end(d: &Driver<'_>, v: &Check<Data>, t: Trial) {
    ACTIVE.set(ACTIVE.get() - 1);
    CACHE.with_borrow_mut(|c| {
        let timer = (MODE.with(|m| *m) == Mode::Compare).then(Instant::now);
        let captured = capture(d, v, &t, c);
        let reason = captured.as_ref().err().copied().unwrap_or("ok");
        let status = match (&t.prediction, &t.old, &captured) {
            (None, _, _) => "miss",
            (Some(_), _, Err(_)) => reason,
            (Some(p), Some(old), Ok((labels, _, atoms))) => {
                if old.labels != *labels {
                    "labels"
                } else {
                    p.compare_atoms(atoms).err().unwrap_or("match")
                }
            }
            _ => unreachable!(),
        };
        if t.prediction.is_some() {
            c.hidden -= 1;
        } else {
            c.plans.remove(&t.addr);
            if let Ok((labels, payload, _)) = captured {
                c.saved += 1;
                c.plans.insert(
                    t.addr.clone(),
                    Rc::new(Plan {
                        id: t.id,
                        entry: t.entry,
                        cells: t.b.cell,
                        pc: t.b.pc,
                        labels,
                        payload,
                    }),
                );
            }
        }
        if let Some(start) = timer {
            let ns = start.elapsed().as_nanos();
            let touches = &c.actions[t.first..];
            let reads = touches.iter().filter(|(_, pass)| !pass).count();
            let log = touches
                .iter()
                .take(64)
                .map(|x| x.0)
                .collect::<Vec<_>>()
                .join("|");
            let id = t.id;
            let prior = t.old.as_ref().map_or(0, |p| p.id);
            eprintln!(
                "pilot {id} {prior} {reason} {status} {} {} {reads} {} {} {ns} -{log}",
                d.labels.len() - t.b.labels,
                touches.len(),
                Rc::strong_count(&t.watch) - 1,
                t.gate
            );
        }
        if ACTIVE.get() == 0 {
            c.events.clear();
            c.actions.clear();
        }
    })
}

fn install(d: &mut Driver<'_>, plan: &Plan, p: Payload) -> Data {
    d.stop_recording();
    for cell in p.image.cells {
        d.cells.push(cell)
    }
    d.publish.extend(p.image.events);
    d.steps.extend(p.image.steps);
    d.list_roots.extend(p.roots);
    for pair in p.flow.chunks_exact(2) {
        d.exit_flow(pair[0], pair[1]);
    }
    let base = d.labels.len();
    for &(op, i, _) in &plan.labels.trace {
        match op {
            "open" => d.labels.push(flow::Region::default()),
            "loop" => d.labels[base + i].repeats = true,
            "close" => d.labels[base + i].closed = true,
            _ => (),
        }
    }
    p.image.value
}

pub(in crate::effect::nominal::syntax::script) fn around<'a>(
    d: &mut Driver<'a>,
    f: &Rc<Definition>,
    mut local: Env,
    bound: apply::BoundAt,
    site: &Node,
    check: impl FnOnce(&mut Driver<'a>, Env, apply::BoundAt) -> Check<Data>,
) -> Check<Data> {
    let mode = MODE.with(|m| *m);
    if mode == Mode::Off {
        return check(d, local, bound);
    }
    let Some(mut t) = begin(d, f, &mut local, site, &bound) else {
        return check(d, local, bound);
    };
    if mode != Mode::Compare
        && let Some(p) = t.prediction.take()
    {
        ACTIVE.set(ACTIVE.get() - 1);
        CACHE.with_borrow_mut(|c| c.hidden -= 1);
        action("skipped-child", false);
        return Ok(install(d, t.old.as_ref().unwrap(), p));
    }
    let result = check(d, local, bound);
    let shadow = t.prediction.is_some();
    end(d, &result, t);
    if shadow {
        action("skipped-child", false);
    }
    result
}

pub(in crate::effect::nominal::syntax::script) fn active() -> bool {
    ACTIVE.get() != 0
}
