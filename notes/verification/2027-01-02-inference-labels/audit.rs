//! Predict into private memory *before* the current check. The original
//! elaborator is always executed and supplies the only published result.
use super::super::bindings::Definition;
use super::{image::Image, suffix, *};
use std::time::Instant;

type Test<T> = Result<T, &'static str>;
thread_local! {static OBS:RefCell<Observer>=RefCell::default();}
#[derive(Default)]
struct Observer {
    stack: Vec<Start>,
    reads: Vec<&'static str>,
    transit: usize,
    events: Vec<suffix::Log>,
    saved: HashMap<Key, Rc<Plan>>,
}
struct Start {
    key: Key,
    id: usize,
    event: usize,
    reads: usize,
    transit: usize,
    entry: Test<Entry>,
    side: Side,
    prior: Option<Rc<Plan>>,
    prediction: Test<Payload>,
    context: &'static str,
    gate: u64,
    build: u64,
}
struct Plan {
    id: usize,
    entry: Entry,
    cells: usize,
    pc: usize,
    labels: suffix::Checked,
    payload: Payload,
}
struct Payload {
    image: Image,
    roots: Vec<(usize, Base)>,
    flow: Vec<usize>,
}
type Side = ([usize; 12], [usize; 9]);
fn snapshot(d: &Driver<'_>) -> Side {
    (
        d.effects.label_side(),
        [
            d.bundled.loaded.len(),
            d.sleeping.len(),
            d.uses.len(),
            d.library.functions.len(),
            d.globals.names.len(),
            d.stored.values.len(),
            d.missed_slot.get() as usize,
            d.conditions.len(),
            d.parameters.len(),
        ],
    )
}

struct Entry {
    owner: Rc<Definition>,
    site: Node,
    visible: effects::Visibility,
    delta: Option<usize>,
    args: Vec<(String, Base, Input)>,
}
enum Input {
    Slot(usize),
    Literal(Value),
}
impl Entry {
    fn read(
        d: &Driver<'_>,
        f: &Rc<Definition>,
        env: &Env,
        site: &Node,
        bound: &apply::BoundAt,
    ) -> Test<Self> {
        if d.calls.is_none()
            || d.cps.is_some()
            || !d.casts.is_empty()
            || d.effects.in_box
            || f.local_loop.is_some()
            || f.recursive.get()
            || !f.clauses.is_empty()
            || f.receiver.is_some()
            || f.lifted.get().is_some()
            || bound.evidence.is_some()
        {
            return Err("context");
        }
        if env.names.is_empty()
            || env.names.len() > 8
            || env.position != f.position
            || env.marker.is_some()
            || env.loop_label.is_some()
            || env.condition.is_some()
            || env.role_slots.is_some()
            || env.peers.is_some()
            || env.slot_stamp.is_some()
            || env.representations.is_some()
            || env.numeric.is_some()
            || env.result_choices.is_some()
        {
            return Err("env");
        }
        let mut args = Vec::with_capacity(env.names.len());
        for (k, v) in env.names.iter() {
            let Data::Scalar(t, x) = v else {
                return Err("type");
            };
            let item = match x {
                Expr::Read(i) if *i > 0 && *i <= d.cells.len() => Input::Slot(i - 1),
                Expr::Literal(v) => Input::Literal(v.clone()),
                _ => return Err("expression"),
            };
            args.push((k.to_owned(), *t, item));
        }
        args.sort_unstable_by(|x, y| x.0.cmp(&y.0));
        let delta = bound
            .pc
            .map(|i| d.steps.len().checked_sub(i).ok_or("bound"))
            .transpose()?;
        Ok(Self {
            owner: f.clone(),
            site: site.clone(),
            visible: env.visible.clone(),
            delta,
            args,
        })
    }
    // Compare all names and literal payloads, including unused parameters.
    // Preserve aliasing in both directions, even after a permutation.
    fn mapping(&self, now: &Entry) -> Test<Vec<(usize, usize)>> {
        if self.args.len() != now.args.len() {
            return Err("arity");
        }
        let mut map = Vec::new();
        for ((a, t, x), (b, u, y)) in self.args.iter().zip(&now.args) {
            if a != b || t != u {
                return Err("shape");
            }
            match (x, y) {
                (Input::Slot(i), Input::Slot(j)) => {
                    if map.iter().any(|(a, b)| (a == i) != (b == j)) {
                        return Err("alias");
                    }
                    map.push((*i, *j))
                }
                (Input::Literal(a), Input::Literal(b)) if a != b => return Err("literal"),
                (Input::Literal(_), Input::Literal(_)) => (),
                _ => return Err("kind"),
            }
        }
        Ok(map)
    }
}

impl Plan {
    fn predict(&self, now: &Entry, base: usize, first: usize) -> Test<Payload> {
        let map = self.entry.mapping(now)?;
        let cell = |i: usize| {
            if i < self.cells {
                return map
                    .iter()
                    .find(|(a, _)| *a == i)
                    .map(|(_, b)| *b)
                    .ok_or("unnamed");
            }
            if i - self.cells >= self.payload.image.cells.len() {
                return Err("outside");
            }
            base.checked_add(i - self.cells).ok_or("overflow")
        };
        let pc = |i: usize| {
            if i < self.pc || i - self.pc > self.payload.image.steps.len() {
                return Err("outside-pc");
            }
            first.checked_add(i - self.pc).ok_or("overflow")
        };
        let image = self.payload.image.moved(cell, pc)?;
        let roots = self
            .payload
            .roots
            .iter()
            .map(|&(i, b)| Ok((cell(i)?, b)))
            .collect::<Test<_>>()?;
        let flow = self
            .payload
            .flow
            .iter()
            .copied()
            .map(cell)
            .collect::<Test<_>>()?;
        Ok(Payload { image, roots, flow })
    }
}

impl Payload {
    fn capture(d: &Driver<'_>, t: &Tape, v: &Data) -> Test<Self> {
        let b = &t.begin;
        if let Some(e) = t.error {
            return Err(e);
        }
        if t.risk & !((1 << 5) | (1 << 7)) != 0 {
            return Err("flags");
        }
        if b.labels >= d.labels.len() {
            return Err("flat");
        }
        if t.end - b.cell > 256 || t.after - b.pc > 512 {
            return Err("large");
        }
        if d.weak.ties.len() != b.ties
            || d.weak.replacements.len() != b.repl
            || d.list_links.len() != b.links
        {
            return Err("links");
        }
        for x in &t.atoms {
            match x {
                Atom::Read(i) if *i < b.cell && !b.env.slots.contains_key(i) => {
                    return Err("unnamed");
                }
                Atom::Write(i) if *i < b.cell => return Err("write"),
                _ => (),
            }
        }
        let image = Image::capture(d, b, v)?;
        let roots = d.list_roots[b.roots..].to_vec();
        let flow = d
            .relocation_edges(b.edges)
            .map(|(kind, i)| if kind == "slot" { Ok(i) } else { Err("pin") })
            .collect::<Test<_>>()?;
        Ok(Self { image, roots, flow })
    }
    fn verify(&self, t: &Tape) -> CheckTape {
        let mut atoms = Vec::with_capacity(t.atoms.len());
        let mut e = Encode { out: &mut atoms };
        let image = &self.image;
        e.tag("cells");
        e.num(image.cells.len());
        for (init, event) in image.cells.iter().zip(&image.events) {
            e.event(event)?;
            e.expr(init)?
        }
        e.tag("steps");
        e.num(image.steps.len());
        for step in &image.steps {
            e.step(step, &image.steps)?
        }
        e.tag("links");
        for k in ["tie", "replace", "link"] {
            e.tag(k);
            e.num(0)
        }
        e.tag("roots");
        e.num(self.roots.len());
        for &(i, b) in &self.roots {
            e.read(i);
            e.num(b as usize)
        }
        e.tag("flow");
        for &i in &self.flow {
            e.tag("slot");
            e.read(i)
        }
        e.tag("output");
        e.data(&image.value, &mut 512)?;
        if atoms != t.atoms {
            return Err("different");
        }
        Ok(())
    }
}

pub(in super::super) fn reset() {
    OBS.set(Observer::default())
}
pub(in super::super) fn visible(name: &'static str, transit: bool) {
    OBS.with_borrow_mut(|o| {
        if !o.stack.is_empty() {
            if transit {
                o.transit += 1
            } else {
                o.reads.push(name)
            }
        }
    });
}
pub(in super::super) fn record(kind: &'static str, id: usize, pc: usize) {
    OBS.with_borrow_mut(|o| {
        if !o.stack.is_empty() {
            o.events.push((kind, id, pc))
        }
    });
}
pub(in super::super) fn block(reason: &'static str) {
    OBS.with_borrow_mut(|o| {
        if !o.stack.is_empty() {
            o.events.push((reason, usize::MAX, usize::MAX))
        }
    });
}
pub(in super::super) fn start(
    d: &Driver<'_>,
    f: &Rc<Definition>,
    local: &Env,
    site: &Node,
    bound: &apply::BoundAt,
    id: usize,
) {
    let key = super::LOG.with_borrow(|h| h.stack.last().unwrap().0);
    OBS.with_borrow_mut(|o| {
        let timer = Instant::now();
        let entry = Entry::read(d, f, local, site, bound);
        let prior = o.saved.get(&key).cloned();
        let context = match (&entry, &prior) {
            (Err(e), _) => *e,
            (_, None) => "cold",
            (Ok(now), Some(old)) => {
                let last = &old.entry;
                if !Rc::ptr_eq(&now.owner, &last.owner) {
                    "owner"
                } else if last.site != now.site {
                    "site"
                } else if last.delta != now.delta {
                    "bound"
                } else if !now.visible.same_visibility(&last.visible) {
                    "visibility"
                } else {
                    "exact"
                }
            }
        };
        let side = snapshot(d);
        let gate = timer.elapsed().as_nanos() as u64;
        let timer = Instant::now();
        let prediction = match (&entry, &prior) {
            (Ok(now), Some(old)) => old.predict(now, d.cells.len(), d.steps.len()),
            _ => Err(context),
        };
        let build = timer.elapsed().as_nanos() as u64;
        o.stack.push(Start {
            key,
            id,
            entry,
            side,
            prior,
            event: o.events.len(),
            reads: o.reads.len(),
            transit: o.transit,
            prediction,
            context,
            gate,
            build,
        })
    })
}
pub(super) fn end(
    d: &Driver<'_>,
    t: &Tape,
    v: &Check<Data>,
    route: &str,
    named: &str,
    prior_id: usize,
) {
    OBS.with_borrow_mut(|o| {
        let s = o.stack.pop().unwrap();
        assert_eq!(s.id, t.id);
        let b = &t.begin;
        let old = s.prior.as_ref();
        if let Some(p) = old {
            assert_eq!(p.id, prior_id)
        }
        let elapsed = Instant::now();
        let events = &o.events[s.event..];
        let labels = if let Some((why, _, _)) = events.iter().find(|(_, id, _)| *id == usize::MAX) {
            Err(*why)
        } else {
            suffix::check(d, b, events)
        };
        let label = labels.as_ref().err().copied().unwrap_or("ok");
        let side = snapshot(d);
        let delta = if s.side.0 != side.0 {
            "effect"
        } else if s.side.1 != side.1 {
            "table"
        } else {
            "same"
        };
        let captured = (|| {
            if let Err(e) = &s.entry {
                return Err(*e);
            }
            if let Err(e) = &labels {
                return Err(*e);
            }
            if delta != "same" {
                return Err(delta);
            }
            Payload::capture(d, t, v.as_ref().map_err(|_| "diagnostic")?)
        })();
        let save = elapsed.elapsed().as_nanos() as u64;
        let status = captured.as_ref().err().copied().unwrap_or("ok");
        let prediction = s.prediction.as_ref().err().copied().unwrap_or("ready");
        let verdict = match (&s.prediction, &labels, old) {
            (Err(_), _, _) => "none",
            _ if status != "ok" => status,
            (Ok(image), Ok(log), Some(old)) => {
                if old.labels != *log {
                    "label-diff"
                } else {
                    image.verify(t).err().unwrap_or("match")
                }
            }
            _ => unreachable!(),
        };
        let (loops, exits) = labels.as_ref().map_or((0, 0), |l| (l.loops, l.exits));
        let n = d.labels.len() - b.labels;
        let prev = old.map_or(0, |p| p.id);
        let context = s.context;
        let entry = s.entry.as_ref().err().copied().unwrap_or("ok");
        let reads = o.reads.len() - s.reads;
        let first = o.reads.get(s.reads).copied().unwrap_or("-");
        let transit = o.transit - s.transit;
        let diff = match (&s.entry, old) {
            (Ok(e), Some(plan)) => e.visible.difference(&plan.entry.visible),
            _ => 99,
        };
        let detail = side
            .0
            .iter()
            .chain(&side.1)
            .zip(s.side.0.iter().chain(&s.side.1))
            .position(|(a, b)| a != b)
            .unwrap_or(99);
        let trace = if let Ok(l) = &labels
            && (1..=2).contains(&l.labels)
            && l.trace.len() <= 16
        {
            l.trace
                .iter()
                .map(|&(op, i, pc)| format!("{op}.{i}.{pc}"))
                .collect::<Vec<_>>()
                .join("|")
        } else {
            "-".to_string()
        };
        eprintln!(
            "audit {} {prev} {entry} {label} {delta} {status} {context} {prediction} {verdict} \
             {n} {loops} {exits} {} {} {} {} {named} \
             {reads} {first} {transit} {diff} {detail} {trace}",
            s.id,
            events.len(),
            s.gate,
            s.build,
            save
        );
        if !matches!(route, "dag" | "reuse") {
            o.saved.remove(&s.key);
            if let (Ok(payload), Ok(labels), Ok(entry)) = (captured, labels, s.entry) {
                if n != labels.labels {
                    unreachable!()
                }
                o.saved.insert(
                    s.key,
                    Rc::new(Plan {
                        id: t.id,
                        entry,
                        cells: b.cell,
                        pc: b.pc,
                        labels,
                        payload,
                    }),
                );
            }
        }
    })
}
