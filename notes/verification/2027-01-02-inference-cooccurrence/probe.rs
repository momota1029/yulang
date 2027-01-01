// Loaded as rows::cooccurrence in the disposable archive only.
use super::*;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicUsize, Ordering};

// A structural screen only. Traverse each path, including repeated subtrees.
// Opaque packages, row annotations and side constraints are outside this screen.
#[derive(Default)]
struct Positions {
    slot: usize,
    multiple: bool,
    inputs: BTreeSet<Id>,
    excluded: BTreeSet<Id>,
    positive: BTreeMap<Id, Vec<usize>>,
}

impl Positions {
    fn visit(&mut self, ty: &Ty, pos: bool) {
        match ty {
            Ty::Input(i, cap) => {
                if !pos && cap.is_none() {
                    self.inputs.insert(*i);
                } else {
                    self.excluded.insert(*i);
                }
            }
            Ty::Output(names, _) => {
                self.slot += 1;
                self.multiple |= multiple(names);
                for &i in names {
                    if pos {
                        let slots = self.positive.entry(i).or_default();
                        if slots.last() != Some(&self.slot) {
                            slots.push(self.slot);
                        }
                    } else {
                        self.excluded.insert(i);
                    }
                }
            }
            Ty::Union(parts) => parts.iter().for_each(|t| self.visit(t, pos)),
            Ty::List(i, item, ..) => {
                self.excluded.insert(*i);
                self.visit(item, pos);
            }
            Ty::Enum(_, item) => self.visit(item, pos),
            Ty::Arrow(dom, _, cod) => {
                self.visit(dom, !pos);
                self.visit(cod, pos);
            }
            Ty::Product(fields, _) => fields.iter().for_each(|(_, t)| self.visit(t, pos)),
            Ty::Top | Ty::Packed(_) => {}
        }
    }

    fn shared(&self) -> bool {
        let mut seen = BTreeSet::new();
        self.positive.iter().any(|(i, slots)| {
            self.inputs.contains(i) && !self.excluded.contains(i) && !seen.insert(slots)
        })
    }
}

fn multiple(names: &[Id]) -> bool {
    names
        .first()
        .is_some_and(|first| names.iter().any(|i| i != first))
}

fn classify(s: &Scheme) -> &'static str {
    let mut body = &s.ty;
    let mut inputs = BTreeSet::new();
    while let Ty::Arrow(dom, _, cod) = body {
        let Ty::Input(name, _) = **dom else {
            return "other";
        };
        inputs.insert(name);
        body = cod;
    }
    let Ty::Output(names, _) = body else {
        return "other";
    };
    if inputs.is_empty() {
        return "other";
    }
    if !multiple(names) || !names.iter().all(|n| inputs.contains(n)) {
        return "flat";
    }
    if s.probe_guard().is_none() || !matches!(&s.elements, Requirements::All(v) if v.is_empty()) {
        return "metadata";
    }
    // Rebuild privately. Do not initialize the engine's relation cache.
    let Some(r) = matched::Relation::read(s) else {
        return "layout";
    };
    if r.substitution(r.arity()).is_none() {
        return "layout";
    }
    let (lower, sources) = r.result();
    if lower != Bound::NEVER {
        return "lower";
    }
    let free: Vec<_> = r.arguments().map(|(_, cap)| cap.is_none()).collect();
    let cols: BTreeSet<_> = sources.filter(|&i| free[i]).collect();
    if cols.len() < 2 { "caps" } else { "candidate" }
}

pub(super) fn observe(event: &str, s: &Scheme, ports: usize) {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let id = s
        .program
        .profile
        .get_or_init(|| NEXT.fetch_add(1, Ordering::Relaxed));
    let mut positions = Positions::default();
    positions.visit(&s.ty, true);
    eprintln!(
        "Y {event} {id} {ports} {} {} {} {} {} {}",
        classify(s),
        positions.multiple as u8,
        positions.shared() as u8,
        s.probe_guard().is_some() as u8,
        s.dispatch.is_some() as u8,
        !s.demands.is_empty() as u8
    );
}
