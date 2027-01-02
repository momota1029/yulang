//! Check local control events before treating the label suffix as movable.
//! Numeric PCs below are relative to the start of the captured instruction tape.
use super::*;

pub(super) type Log = (&'static str, usize, usize);

#[derive(Default)]
struct Local {
    exits: Vec<usize>,
    repeated: bool,
    closed: bool,
}

#[derive(PartialEq, Eq)]
pub(super) struct Checked {
    pub(super) trace: Vec<Log>,
    pub(super) loops: usize,
    pub(super) exits: usize,
    pub(super) labels: usize,
}

pub(super) fn check(d: &Driver<'_>, b: &Mark, events: &[Log]) -> Result<Checked, &'static str> {
    let suffix = d.labels.get(b.labels..).ok_or("label-shrink")?;
    let steps = d.steps.get(b.pc..).ok_or("pc-shrink")?;
    let mut locals = Vec::<Local>::with_capacity(suffix.len());
    let mut out = Checked {
        trace: Vec::with_capacity(events.len()),
        loops: 0,
        exits: 0,
        labels: suffix.len(),
    };
    let mut expected = std::collections::VecDeque::new();
    for &(op, id, pc) in events {
        if op == "blocked" {
            return Err("blocked");
        }
        let Some(pc) = pc.checked_sub(b.pc).filter(|&i| i <= steps.len()) else {
            return Err("outside-pc");
        };
        if op == "patch" {
            let at = id.checked_sub(b.pc).ok_or("prior-patch")?;
            match steps.get(at) {
                Some(Step::Jump(to)) if *to == b.pc + pc => {
                    if expected.pop_front() != Some((at, pc)) {
                        return Err("unexpected-jump");
                    }
                }
                Some(Step::Unless { target, .. })
                    if *target == b.pc + pc && expected.is_empty() =>
                {
                    ()
                }
                _ => return Err("changed-patch"),
            }
            out.trace.push((op, at, pc));
            continue;
        }
        if !expected.is_empty() {
            return Err("missing-patch");
        }
        let i = id.checked_sub(b.labels).ok_or("external")?;
        out.trace.push((op, i, pc));
        if op == "open" {
            if i != locals.len() {
                return Err("allocation");
            }
            locals.push(Local::default());
            continue;
        }
        let r = locals.get_mut(i).ok_or("future")?;
        if r.closed {
            return Err("closed");
        }
        match op {
            "unit" => (),
            "join" => return Err("nonunit"),
            "loop" => {
                r.repeated = true;
                out.loops += 1;
            }
            "leave" => {
                r.exits.push(pc);
                out.exits += 1;
            }
            "close" => {
                expected.extend(r.exits.drain(..).map(|at| (at, pc)));
                r.closed = true;
            }
            _ => return Err("event"),
        }
    }
    if !expected.is_empty() {
        return Err("missing-patch");
    }
    if suffix.len() != locals.len()
        || !suffix
            .iter()
            .zip(locals)
            .all(|(r, x)| x.closed && r.sealed_label() && x.repeated == r.repeats)
    {
        return Err("unsealed");
    }
    Ok(out)
}
