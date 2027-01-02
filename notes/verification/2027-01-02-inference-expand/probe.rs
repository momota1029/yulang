//! Diagnostic-only tracker for the disposable source archive.
use super::{bindings::Definition, *};
use std::cell::RefCell;
use std::time::Instant;

thread_local! {
    static MODE:u8=match std::env::var("YU_EXPAND").as_deref() {
        Ok("events")=>1, Ok("clock")=>2, _=>0
    };
    static LOG:RefCell<Log>=RefCell::default();
}

#[derive(Default)]
struct Log {
    stack: Vec<Frame>,
    rows: Vec<Frame>,
    bodies: rustc_hash::FxHashMap<Node, usize>,
    layouts: rustc_hash::FxHashMap<Vec<String>, usize>,
    numeric: Vec<Rc<rows::arithmetic::Selection>>,
}
#[derive(Default)]
struct Frame {
    id: usize,
    parent: usize,
    body: usize,
    site: usize,
    layout: usize,
    numbers: usize,
    flags: u32,
    depth: usize,
    before: [usize; 4],
    class: &'static str,
    route: &'static str,
    decision: &'static str,
    output: &'static str,
    stage: usize,
    ns: [u64; 7],
    stamp: Option<Instant>,
}
impl Frame {
    fn charge(&mut self) {
        if let Some(start) = self.stamp.take() {
            self.ns[self.stage] += start.elapsed().as_nanos() as u64;
        }
    }
    fn resume(&mut self) {
        if MODE.with(|mode| *mode) == 2 {
            self.stamp = Some(Instant::now());
        }
    }
}
fn label(v: &Data) -> &'static str {
    match v {
        Data::Scalar(_, Expr::Read(_)) => "read",
        Data::Scalar(_, Expr::Literal(_)) => "literal",
        Data::Scalar(..) => "scalar",
        Data::Inferred(..) => "inferred",
        Data::Sequence(_) => "sequence",
        Data::List(..) => "list",
        Data::Tuple(..) => "tuple",
        Data::Record(..) => "record",
        Data::Cell(..) => "cell",
        Data::Function(..) => "fn",
        Data::Lambda(..) => "lambda",
        Data::Partial(..) => "partial",
        Data::Callback(..) => "callback",
        Data::Packed(..) => "packed",
        Data::Pending(..) => "pending",
        Data::Variant(..) => "variant",
        Data::Choice(..) => "choice",
        Data::Dense(..) => "dense",
        Data::Columns(..) => "columns",
        _ => "other",
    }
}
fn shape(v: &Data, remaining: &mut usize) -> String {
    if *remaining == 0 {
        return "*".into();
    }
    *remaining -= 1;
    match v {
        Data::Scalar(b, _) => format!("{}-{b:?}", label(v)),
        Data::Inferred(_, b) => format!("i-{b:?}"),
        Data::Tuple(xs) if xs.len() <= *remaining => format!(
            "({})",
            xs.iter()
                .map(|x| shape(x, remaining))
                .collect::<Vec<_>>()
                .join("/")
        ),
        Data::Record(owner, fields) => format!("r-{owner:?}-{}", fields.len()),
        _ => label(v).to_string(),
    }
}
fn state(d: &Driver<'_>) -> [usize; 4] {
    [
        d.cells.len(),
        d.steps.len(),
        d.effects.pending(),
        d.weak.ties.len(),
    ]
}
pub(super) fn start(d: &Driver<'_>, f: &Definition, local: &Env, site: &Node) {
    if MODE.with(|mode| *mode) == 0 {
        return;
    }
    LOG.with_borrow_mut(|l| {
        if let Some(p) = l.stack.last_mut() {
            p.charge();
        }
        let mut r = Frame {
            class: "bypass",
            decision: "none",
            route: "dag",
            id: l.stack.len() + l.rows.len() + 1,
            parent: l.stack.last().map_or(0, |p| p.id),
            ..Default::default()
        };
        if MODE.with(|mode| *mode) == 1 {
            let n = l.bodies.len() + 1;
            r.body = *l.bodies.entry(f.body.clone()).or_insert_with(|| {
                let root = f.body.ancestors().last().unwrap();
                let file = d
                    .link
                    .and_then(|link| link.documentation_program(&root))
                    .map_or("-", |m| m.file());
                let name = f
                    .body
                    .ancestors()
                    .find(|i| i.kind() == K::BindingStatement)
                    .and_then(|b| {
                        b.descendants_with_tokens()
                            .filter_map(|x| x.into_token())
                            .find(|t| t.kind() == K::Identifier)
                    })
                    .map_or_else(|| "-".to_owned(), |t| t.text().to_string());
                eprintln!(
                    "body {n} {file} {} {} {name} {} {}",
                    u32::from(f.body.text_range().start()),
                    u32::from(f.body.text_range().end()),
                    f.params.len(),
                    f.references.len()
                );
                n
            });
            r.site = u32::from(site.text_range().start()) as usize;
            r.depth = d.depth as usize;
            let mut args = local
                .names
                .iter()
                .map(|(k, v)| format!("{k}:{}", shape(v, &mut 32)))
                .collect::<Vec<_>>();
            args.sort_unstable();
            let next = l.layouts.len() + 1;
            r.layout = *l.layouts.entry(args).or_insert_with_key(|a| {
                eprintln!("shape {next} {:?}", a);
                next
            });
            if let Some(x) = &local.numeric {
                r.numbers = 1 + l.numeric.iter().position(|y| x == y).unwrap_or_else(|| {
                    l.numeric.push(x.clone());
                    l.numeric.len() - 1
                });
            }
            for (i, b) in [
                f.module_binding,
                f.recursive.get(),
                f.receiver.is_some(),
                f.lifted.get().is_some(),
                f.inferred.get().is_some(),
                !f.clauses.is_empty(),
                f.result.is_some(),
                f.local_loop.is_some(),
                local.numeric.is_some(),
                local.result_choices.is_some(),
                local.representations.is_some(),
                local.role_slots.is_some(),
                local.slot_stamp.is_some(),
                local.peers.is_some(),
                local.marker.is_some(),
                local.loop_label.is_some(),
                local.condition.is_some(),
                d.effects.in_box,
                local.names.len() != f.params.len(),
                f.inferred
                    .get()
                    .is_some_and(|s| s.pure_call(f.params.len())),
            ]
            .into_iter()
            .enumerate()
            {
                r.flags |= (b as u32) << i;
            }
            r.before = state(d);
        }
        l.stack.push(r);
        l.stack.last_mut().unwrap().resume();
    });
}

fn current(f: impl FnOnce(&mut Frame)) {
    if MODE.with(|mode| *mode) != 0 {
        LOG.with_borrow_mut(|l| f(l.stack.last_mut().unwrap()));
    }
}
pub(super) fn stage(n: usize) {
    if MODE.with(|mode| *mode) == 2 {
        current(|p| {
            p.charge();
            p.stage = n;
            p.resume();
        });
    }
}
pub(super) fn dag(reason: &'static str) {
    current(|r| r.class = reason)
}
pub(super) fn route(reason: &'static str) {
    current(|r| r.route = reason)
}
pub(super) fn scalar(reason: &'static str) {
    current(|r| r.decision = reason)
}
pub(super) fn end(d: &Driver<'_>, v: &Check<Data>) {
    if MODE.with(|mode| *mode) == 0 {
        return;
    }
    LOG.with_borrow_mut(|l| {
        let mut r = l.stack.pop().unwrap();
        r.charge();
        if MODE.with(|mode| *mode) == 1 {
            r.output = v.as_ref().map_or("error", label);
            let after = state(d);
            for (o, n) in r.before.iter_mut().zip(after) {
                *o = n.saturating_sub(*o);
            }
        }
        l.rows.push(r);
        if let Some(p) = l.stack.last_mut() {
            p.resume();
        }
    });
}
pub(super) fn reset() {
    if MODE.with(|mode| *mode) != 0 {
        LOG.set(Log::default())
    }
}
pub(super) fn flush() {
    if MODE.with(|mode| *mode) == 0 {
        return;
    }
    LOG.with_borrow_mut(|l| {
        assert!(l.stack.is_empty());
        for r in l.rows.drain(..) {
            if MODE.with(|mode| *mode) == 1 {
                let [a, b, c, e] = r.before;
                eprintln!(
                    "visit {} {} {} {} {} {} {} {} {} {} {} {} {a} {b} {c} {e}",
                    r.id,
                    r.parent,
                    r.body,
                    r.site,
                    r.layout,
                    r.numbers,
                    r.flags,
                    r.depth,
                    r.class,
                    r.route,
                    r.decision,
                    r.output
                );
            } else {
                let [a, b, c, e, f, g, h] = r.ns;
                eprintln!(
                    "clock {} {} {} {} {a} {b} {c} {e} {f} {g} {h}",
                    r.id, r.class, r.route, r.decision
                );
            }
        }
    });
}
