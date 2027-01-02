//! Terminal cut experiment only. Keep ordinary prefix decisions intact.
use super::*;

thread_local! {
    static MODE: String=std::env::var("YU_BOUNDARY").unwrap_or_default();
    static TRACK: Cell<bool>=const{Cell::new(false)};
}

pub(super) fn enabled() -> bool {
    MODE.with(|m| matches!(m.as_str(), "exact" | "split" | "inspect"))
}
pub(super) fn inspect() -> bool {
    MODE.with(|m| m == "inspect")
}
pub(super) fn track(on: bool) {
    TRACK.set(on)
}

pub(super) struct Domain {
    root: Node,
    common: usize,
}

pub(super) fn domain(d: &Driver<'_>) -> Result<Domain, usize> {
    let link = d.link.unwrap();
    let origins = &d.stored.study_origins;
    let root = link.boundary_entry().ok_or(1usize)?;
    if !d.weak.boundary_simple() || !d.stored.cell_items.is_empty() {
        return Err(2);
    }
    if !root.children().all(|n| match n.kind() {
        K::UseDeclaration | K::OperatorChain => true,
        K::BindingStatement => link.boundary_plain(&n),
        _ => false,
    }) {
        return Err(3);
    }
    let mut common = 0;
    for (i, (k, n, role)) in origins.iter().enumerate() {
        // Reject reused indices, holes, non-value origins and interleaving.
        if *k != i || !role.starts_with("binding ") {
            return Err(4);
        }
        if link.in_bundled_program(n) {
            if i != common {
                return Err(5);
            }
            common += 1;
        } else if !matches!(link.source_of(n), Some(None)) || n.kind() != K::BindingStatement {
            return Err(6);
        }
    }
    if common == origins.len() || d.weak.study_len() != origins.len() {
        return Err(7);
    }
    Ok(Domain {
        root: root.clone(),
        common,
    })
}

pub(super) fn permit(step: &Step, prior: &Step, book: &Book, d: &Driver<'_>) -> bool {
    let (Some(a), Some(b)) = (&step.domain, &prior.domain) else {
        return false;
    };
    let saved = book.tables.as_ref().unwrap();
    if a.common != b.common || saved.origins[..a.common] != d.stored.study_origins[..a.common] {
        return false;
    }
    if MODE.with(|m| m == "exact") {
        // Structural equality is an additional restriction on this variant.
        return a.root.green().as_ref() == b.root.green().as_ref();
    }
    true
}

#[derive(Default, PartialEq, Eq)]
pub(super) struct Footprint {
    veto: bool,
    queries: Vec<Query>,
    paths: Vec<Path>,
}

#[derive(PartialEq, Eq)]
struct Query {
    site: Node,
    position: Option<usize>,
    name: String,
    key: Option<String>,
}

fn record(f: impl FnOnce(&mut Footprint, usize)) {
    if !TRACK.get() {
        return;
    }
    FRAME.with_borrow_mut(|frame| {
        let frame = frame.as_mut().unwrap();
        let limit = frame.step.domain.as_ref().unwrap().common;
        f(frame.current.boundary.as_deref_mut().unwrap(), limit);
    });
}

pub(in super::super::super) fn touch(key: usize) {
    record(|p, n| p.veto |= key >= n);
}
pub(in super::super::super) fn reject() {
    record(|p, _| p.veto = true);
}

pub(in super::super::super) fn linked(d: &Driver<'_>, key: &str, value: Option<&Data>) {
    record(|p, _| {
        p.veto |= !d.link.unwrap().boundary_slot(key) || matches!(value, None | Some(Data::Cell(_)))
    });
}

pub(in super::super::super) fn query(
    position: Option<usize>,
    name: &str,
    site: &Node,
    v: &Check<Option<(&Data, Option<&str>)>>,
) {
    record(|p, _| {
        let key = match v {
            Ok(Some((Data::Cell(_), _))) => {
                p.veto = true;
                return;
            }
            Ok(Some((_, Some(k)))) => Some((*k).to_owned()),
            Ok(None) => None,
            _ => {
                p.veto = true;
                return;
            }
        };
        p.queries.push(Query {
            site: site.clone(),
            position,
            name: name.to_owned(),
            key,
        });
    });
}

#[derive(PartialEq, Eq)]
struct Path {
    position: Option<usize>,
    name: String,
    head: Node,
    tails: Vec<Node>,
    key: Option<String>,
}

pub(in super::super::super) fn path(
    position: Option<usize>,
    name: &str,
    head: &Node,
    tails: &[Node],
    value: &Check<Option<String>>,
) {
    record(|p, _| {
        let Ok(key) = value else {
            p.veto = true;
            return;
        };
        p.paths.push(Path {
            position,
            name: name.to_owned(),
            head: head.clone(),
            tails: tails.to_vec(),
            key: key.clone(),
        });
    });
}

impl Path {
    fn agrees(&self, d: &Driver<'_>) -> bool {
        let link = d.link.unwrap();
        link.in_bundled_program(&self.head)
            && self.key.as_ref().is_none_or(|k| link.boundary_slot(k))
            && d.linked_path_key(self.position, &self.name, &self.head, &self.tails)
                .as_ref()
                .ok()
                == Some(&self.key)
    }
}

impl Footprint {
    pub(super) fn counts(&self) -> (usize, usize, usize) {
        (
            self.queries.len(),
            self.queries.iter().filter(|q| q.key.is_none()).count(),
            self.paths.len(),
        )
    }
}

impl Query {
    // Re-evaluate lexical resolution, including negative queries. Never
    // initialize a deferred slot, call linked_value or mark a missed slot.
    fn agrees(&self, d: &Driver<'_>) -> bool {
        let link = d.link.unwrap();
        let name = &self.name;
        if !link.in_bundled_program(&self.site) || d.bundled.local(name, &self.site).is_some() {
            return false;
        }
        let Ok(now) = link.value_key(self.position, name, &self.site, || {
            d.globals.get(name).is_some()
        }) else {
            return false;
        };
        if now != self.key.as_deref() {
            return false;
        }
        match now {
            Some(k) => {
                link.boundary_slot(k)
                    && !(d.deferred.is_some() && link.file_local(name, k).is_some())
                    && (d.globals.get(k).or_else(|| d.bundled.imported(k)))
                        .is_some_and(|v| !matches!(v, Data::Cell(_)))
            }
            None => {
                d.bundled.imports.named(name).is_none()
                    && d.globals.get(name).is_none()
                    && matches!(d.bundled.imports.lookup(name, &self.site), Ok(None))
            }
        }
    }
}

fn safe(s: &Scheme, n: usize) -> bool {
    s.stored.is_none_or(|k| k < n) && s.captures.as_ref().is_none_or(|c| c.boundary_safe(n))
}

pub(super) fn observe(frame: &mut Frame, s: Option<&Arc<Scheme>>) {
    if let Some(p) = frame.current.boundary.as_deref_mut()
        && let Some(s) = s
    {
        p.veto |= !safe(s, frame.step.domain.as_ref().unwrap().common);
    }
}

pub(super) fn guard(a: &Answer, frame: &Frame, d: &Driver<'_>) -> usize {
    let n = frame.step.domain.as_ref().unwrap().common;
    let Some(p) = &a.seen.boundary else { return 8 };
    if p.veto {
        return 9;
    }
    if !p.queries.iter().all(|q| q.agrees(d)) || !p.paths.iter().all(|q| q.agrees(d)) {
        return 10;
    }
    for k in a.seen.stored.keys() {
        let fixed = match k {
            Key::Name(name) => d.link.unwrap().boundary_slot(name),
            Key::Binding(key) => *key < n,
        };
        if !fixed || !d.stored.study_value(k).is_none_or(|s| safe(s, n)) {
            return 11;
        }
    }
    let changes = &a.changes;
    let outputs = changes
        .headers
        .iter()
        .filter_map(|h| h.scheme.as_ref())
        .chain(local_schemes(&changes.plans));
    if !outputs.into_iter().all(|s| safe(s, n)) {
        return 12;
    }
    0
}
