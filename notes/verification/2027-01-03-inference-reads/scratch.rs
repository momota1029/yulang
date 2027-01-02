//! Offline address prediction for the single-scalar shared code path.
use super::*;
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct Shared {
    node: Node,
    base: Base,
    numeric: Option<Rc<rows::arithmetic::Selection>>,
    pub(super) input: usize,
    depth: usize,
    width: usize,
    signature: Vec<Atom>,
}

fn signature(
    d: &Driver<'_>,
    input: usize,
    steps: &[Step],
    value: &Data,
) -> Result<(usize, Vec<Atom>), &'static str> {
    let mut next = input + 1;
    for step in steps {
        match step {
            Step::EvalRange { start, end } if *start == next && end > start => next = *end,
            Step::Primitive(p) if p.result == next => next += p.op.signature().1.len(),
            Step::Jump(_) | Step::Unless { .. } => (),
            _ => return Err("control"),
        }
    }
    let width = next - input;
    let xs = d
        .cells
        .tail(input)
        .and_then(|s| s.get(..width))
        .ok_or("width")?;
    // Shared calls overwrite the sole argument with a Set. Its original
    // source belongs to the compiling invocation and never runs on reuse.
    if !matches!(xs.first(),Some(Expr::Read(i)) if *i>0 && *i<=input)
        || !d.publish[input..next]
            .iter()
            .all(|e| matches!(e, Event::Private))
    {
        return Err("input");
    }
    let mut signature = Vec::new();
    let mut enc = Encode {
        out: &mut signature,
    };
    for x in &xs[1..] {
        enc.expr(x)?;
    }
    enc.tag("steps");
    for step in steps {
        enc.step(step, steps)?;
    }
    enc.tag("output");
    enc.data(value, &mut 8)?;
    for a in &mut signature {
        match a {
            Atom::Read(i) | Atom::Write(i) if (input..next).contains(i) => *i -= input,
            Atom::Read(_) | Atom::Write(_) | Atom::Bound(_) => return Err("address"),
            Atom::Pc(i) if *i > steps.len() => return Err("pc"),
            _ => (),
        }
    }
    Ok((width, signature))
}

pub(super) fn pool(d: &Driver<'_>) -> Vec<Rc<Shared>> {
    let mut out = Vec::new();
    d.scalar_calls
        .scratch_visit(|node, base, input, depth, numeric, steps, value| {
            if let Ok((width, signature)) = signature(d, input, steps, &value) {
                out.push(Rc::new(Shared {
                    node: node.clone(),
                    base,
                    input,
                    depth,
                    numeric: numeric.clone(),
                    width,
                    signature,
                }));
            }
        });
    out
}
impl Shared {
    fn contains(&self, slot: usize) -> bool {
        (self.input..self.input + self.width).contains(&slot)
    }
    fn target(&self, now: &Mark) -> Result<usize, &'static str> {
        let mut candidates = now
            .scratch_pool
            .iter()
            .filter(|x| x.node == self.node && x.base == self.base && x.numeric == self.numeric);
        let target = candidates.next().ok_or("missing-template")?;
        if candidates.next().is_some() {
            return Err("duplicate-template");
        }
        if target.depth < self.depth
            || target.width != self.width
            || target.signature != self.signature
        {
            return Err("template");
        }
        if now.env.slots.keys().any(|&i| target.contains(i)) {
            return Err("scratch-alias");
        }
        Ok(target.input)
    }
}
#[derive(Default)]
pub(super) struct Plan {
    prior: Option<usize>,
    map: HashMap<usize, usize>,
    owners: BTreeMap<String, usize>,
    writes: BTreeSet<String>,
    fixed: usize,
    mapped: usize,
    shifted: usize,
    error: Option<&'static str>,
}

pub(super) fn plan(old: Option<&Tape>, now: &Mark) -> Plan {
    let mut p = Plan::default();
    let Some(old) = old else { return p };
    p.prior = Some(old.id);
    let a = &old.begin;
    let mut seen = HashSet::new();
    let mut used = HashSet::new();
    for atom in &old.atoms {
        let (Atom::Read(i) | Atom::Write(i)) = *atom else {
            continue;
        };
        if i >= a.cell {
            continue;
        }
        let names = a.env.slots.get(&i);
        if let Some(names) = names
            && matches!(atom, Atom::Write(_))
        {
            p.writes
                .extend(names.iter().map(|s| s.replace([' ', '|'], "_")));
        }
        if !seen.insert(i) {
            continue;
        }
        let found = if names.is_some() {
            external(a, now, i)
        } else {
            p.fixed += 1;
            let mut owners = a.scratch_pool.iter().filter(|s| s.contains(i));
            let owner = owners.next();
            let offset = owner.map_or_else(
                || "?".to_owned(),
                |s| u32::from(s.node.text_range().start()).to_string(),
            );
            *p.owners.entry(offset).or_default() += 1;
            match owner {
                None => Err("no-owner"),
                Some(_) if owners.next().is_some() => Err("overlap"),
                Some(s) if a.env.slots.keys().any(|&k| s.contains(k)) => Err("old-alias"),
                Some(s) => s.target(now).map(|j| j + (i - s.input)),
            }
        };
        let j = match found {
            Ok(j) if j < now.cell && used.insert(j) => j,
            Ok(_) => {
                p.error.get_or_insert("collision");
                continue;
            }
            Err(e) => {
                p.error.get_or_insert(e);
                continue;
            }
        };
        if names.is_none() {
            p.mapped += 1;
            p.shifted += usize::from(i != j);
        }
        p.map.insert(i, j);
    }
    p
}
pub(super) fn report(old: Option<&Tape>, new: &Tape) {
    let p = &new.begin.scratch_plan;
    let status = match (new.error, old) {
        (Some(e), _) => e,
        _ if old.map(|x| x.id) != p.prior => "changed",
        (_, None) => "cold",
        (_, Some(old)) => p
            .error
            .or_else(|| compare_scratch(old, new, &p.map).err())
            .unwrap_or("match"),
    };
    let owners = p
        .owners
        .iter()
        .map(|(name, n)| format!("{name}:{n}"))
        .collect::<Vec<_>>()
        .join("|");
    let writes = p.writes.iter().cloned().collect::<Vec<_>>().join("|");
    eprintln!(
        "scratch {} {} {status} {} {} {} {} {}",
        new.id,
        p.prior.unwrap_or(0),
        p.fixed,
        p.mapped,
        p.shifted,
        if owners.is_empty() { "-" } else { &owners },
        if writes.is_empty() { "-" } else { &writes }
    );
}
