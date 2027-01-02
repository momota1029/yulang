//! Observer only. No predicted output is installed in the compiler.
use super::*;
use std::cell::{Cell, RefCell};
use std::collections::HashSet;
mod ambient;
mod encode;
mod handler;
mod list;
use ambient::Ambient;
use encode::{Atom, Encode};
type CheckTape = Result<(), &'static str>;
type Key = (usize, usize, usize, usize, u32, usize, usize, usize);

thread_local! {
    static NEXT:Cell<usize>=const{Cell::new(0)};
    static LOG:RefCell<History>=RefCell::default();
}
pub(super) fn driver() -> usize {
    NEXT.set(NEXT.get() + 1);
    NEXT.get()
}
pub(super) fn reset() {
    LOG.set(History::default())
}
pub(super) fn cast(i: usize, pc: usize) {
    LOG.with_borrow_mut(|h| {
        if !h.stack.is_empty() {
            h.casts.push((i, pc))
        }
    })
}
pub(super) fn first_use() {
    LOG.with_borrow_mut(|h| h.first += 1);
}
pub(super) fn exit(id: usize) {
    LOG.with_borrow_mut(|h| {
        if !h.stack.is_empty() {
            h.exits.push(id)
        }
    })
}

#[derive(Default)]
struct History {
    stack: Vec<(Key, Mark)>,
    plans: HashMap<Key, Tape>,
    casts: Vec<(usize, usize)>,
    exits: Vec<usize>,
    first: usize,
}
struct Mark {
    env: Ambient,
    cell: usize,
    pc: usize,
    ties: usize,
    repl: usize,
    roots: usize,
    links: usize,
    edges: usize,
    sends: usize,
    labels: usize,
    refs: usize,
    casts: usize,
    first: usize,
    exits: usize,
    side: [usize; 13],
}
struct Tape {
    begin: Mark,
    end: usize,
    after: usize,
    atoms: Vec<Atom>,
    risk: u32,
    error: Option<&'static str>,
    id: usize,
}

pub(super) fn begin(
    d: &Driver<'_>,
    local: &Env,
    site: &Node,
    body: usize,
    layout: usize,
    numbers: usize,
    flags: u32,
    depth: usize,
    offset: usize,
) {
    LOG.with_borrow_mut(|h| {
        let parent = h.stack.last().map_or(0, |x| x.0.1);
        let driver = d.calls.as_ref().map_or(0, |x| x.serial);
        let key = (driver, body, layout, numbers, flags, depth, parent, offset);
        let mut env = Ambient::default();
        env.collect(local, site, "", 0);
        let mark = Mark {
            env,
            cell: d.cells.len(),
            pc: d.steps.len(),
            ties: d.weak.ties.len(),
            repl: d.weak.replacements.len(),
            roots: d.list_roots.len(),
            links: d.list_links.len(),
            edges: d.relocation_edge_count(),
            sends: d.effects.pending(),
            labels: d.labels.len(),
            refs: d.next_cell,
            casts: h.casts.len(),
            first: h.first,
            exits: h.exits.len(),
            side: d.relocation_side(),
        };
        h.stack.push((key, mark));
    })
}

// Each earlier absolute address has one image, including every repeated
// alias. A fixed anchor is an explicit hypothesis about an unbound slot.
fn external(old: &Mark, now: &Mark, i: usize) -> Result<usize, &'static str> {
    let Some(names) = old.env.slots.get(&i) else {
        return if i < now.cell {
            Ok(i)
        } else {
            Err("anchor-range")
        };
    };
    let slot = *now.env.values.get(&names[0]).ok_or("missing-name")?;
    if slot >= now.cell {
        return Err("input-range");
    }
    if now.env.slots.get(&slot) != Some(names) {
        return Err("alias");
    }
    Ok(slot)
}

fn predict(old: &Tape, new: &Tape, shift: bool) -> Result<(), &'static str> {
    let a = &old.begin;
    let b = &new.begin;
    let moved = |i: usize| {
        if i < a.cell {
            if shift {
                return b.cell.checked_sub(a.cell - i).ok_or("shift-range");
            }
            return external(a, b, i);
        }
        if i >= old.end {
            return Err("outside");
        }
        Ok(b.cell + (i - a.cell))
    };
    let mut section = "cells";
    for (x, y) in old.atoms.iter().zip(&new.atoms) {
        if let Atom::Tag(t @ ("cells" | "steps" | "links" | "roots" | "flow" | "output")) = *x {
            section = t;
        }
        let equal = match (x, y) {
            (Atom::Read(i), Atom::Read(j)) | (Atom::Write(i), Atom::Write(j)) => {
                let target = moved(*i)?;
                if target != *j && *i < a.cell {
                    return Err(if a.env.slots.contains_key(i) {
                        "named-slot"
                    } else {
                        "anchor"
                    });
                }
                target == *j
            }
            (Atom::Pc(i), Atom::Pc(j)) => {
                if !(a.pc..=old.after).contains(i) {
                    return Err("external-pc");
                }
                b.pc + (i - a.pc) == *j
            }
            (Atom::Bound(i), Atom::Bound(j)) => {
                if !(a.cell..=old.end).contains(i) {
                    return Err("external-bound");
                }
                b.cell + (i - a.cell) == *j
            }
            (Atom::Literal(x), Atom::Literal(y)) if x != y => return Err("literal"),
            _ => x == y,
        };
        if !equal {
            return Err(section);
        }
    }
    if old.atoms.len() != new.atoms.len() {
        return Err(section);
    }
    if old.end - a.cell != new.end - b.cell || old.after - a.pc != new.after - b.pc {
        return Err("length");
    }
    Ok(())
}

pub(super) fn finish(d: &Driver<'_>, result: &Check<Data>, id: usize, route: &str) {
    LOG.with_borrow_mut(|h| {
        let (key, b) = h.stack.pop().unwrap();
        let n = d.cells.len();
        let m = d.steps.len();
        let mut risk = 0u32;
        for (i, flag) in [
            d.effects.pending() != b.sends,
            h.casts[b.casts..]
                .iter()
                .any(|(i, pc)| *i < b.cell || *pc < b.pc),
            h.exits[b.exits..].iter().any(|&i| i < b.labels),
            h.first != b.first,
            d.next_cell != b.refs,
            d.labels.len() != b.labels,
            b.env.opaque,
            b.env.aliases,
        ]
        .into_iter()
        .enumerate()
        {
            risk |= (flag as u32) << i
        }
        for (i, (x, y)) in d.relocation_side().into_iter().zip(b.side).enumerate() {
            risk |= ((x != y) as u32) << (8 + i);
        }
        let mut atoms = Vec::new();
        let error = if route == "dag" || route == "reuse" {
            Some("existing")
        } else if key.0 == 0 {
            Some("driver")
        } else if n < b.cell || m < b.pc {
            Some("shrink")
        } else if m - b.pc > 8192 || n - b.cell > 8192 {
            Some("large")
        } else if let Ok(value) = result {
            Encode { out: &mut atoms }.region(d, &b, value).err()
        } else {
            Some("diagnostic")
        };
        let mut reads = HashSet::new();
        let mut writes = HashSet::new();
        let mut fixed = HashSet::new();
        let mut jumps = 0;
        let mut handler = false;
        let mut bad = false;
        for token in &atoms {
            let (set, i) = match token {
                Atom::Tag("opaque-scalar" | "opaque-list" | "opaque-closure") => {
                    risk |= 1 << 22;
                    continue;
                }
                Atom::Tag("module-call") => {
                    risk |= 1 << 23;
                    continue;
                }
                Atom::Tag("handler") => {
                    handler = true;
                    continue;
                }
                Atom::Pc(i) => {
                    jumps += 1;
                    bad |= !(b.pc..=m).contains(i);
                    continue;
                }
                Atom::Bound(i) => {
                    bad |= !(b.cell..=n).contains(i);
                    continue;
                }
                Atom::Read(i) => (&mut reads, *i),
                Atom::Write(i) => (&mut writes, *i),
                _ => continue,
            };
            bad |= i >= n;
            if i < b.cell {
                set.insert(i);
                if !b.env.slots.contains_key(&i) {
                    fixed.insert(i);
                }
            }
        }
        risk |= (handler as u32) << 21;
        let error = error.or(bad.then_some("outside"));
        let new = Tape {
            begin: b,
            end: n,
            after: m,
            atoms,
            risk,
            error,
            id,
        };
        let old = h.plans.get(&key);
        let prior = old.map_or(0, |p| p.id);
        let compare = |shift| match (new.error, old) {
            (Some(e), _) => e,
            (_, None) => "cold",
            (_, Some(p)) if p.error.is_some() => "previous",
            (_, Some(p)) => match predict(p, &new, shift) {
                Ok(()) => "match",
                Err(e) => e,
            },
        };
        let named = compare(false);
        let shift = compare(true);
        eprintln!(
            "region {id} {prior} {} {named} {shift} {risk} {} {} {} {} {jumps} {} {} {} {}",
            error.unwrap_or("ok"),
            old.map_or(0, |p| p.risk),
            reads.len(),
            writes.len(),
            fixed.len(),
            new.atoms.len(),
            d.list_roots.len() - new.begin.roots,
            d.list_links.len() - new.begin.links,
            d.relocation_edge_count() - new.begin.edges
        );
        if !matches!(error, Some("existing" | "diagnostic" | "driver")) {
            if new.error.is_some() {
                h.plans.remove(&key);
            } else {
                h.plans.insert(key, new);
            }
        }
    });
}
