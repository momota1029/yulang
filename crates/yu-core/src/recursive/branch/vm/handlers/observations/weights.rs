//! Supplemental signed probes over the actual Script stack. Neither
//! the synthetic start vectors nor synthetic debits are attributed to
//! the source program. Reset the copied request from the Send operands
//! before traversing its saved prefix, including on a cursor retry.
use super::{super::*, REPORT};
use crate::effect::stack::Window;

type Sample = (bool, Option<(usize, usize, usize)>);

fn measure(
    send: &Send,
    request: &Request,
    steps: &[Step],
    start: usize,
    prior: &[&Frame],
    heads: &[&Frame],
    input: &signed::Input,
) -> Vec<Sample> {
    let mut rows = signed::Cache::new(input, &send.hidden);
    let hidden = match &input.debits {
        None => dispatch::Mask::Shared(send.hidden.clone()),
        Some(xs) => dispatch::Mask::Edited(xs.iter().map(|&(owner, _)| owner).collect()),
    };
    let sources = request.sources.as_deref().expect("missing source operands");
    let mut q = Request {
        send: request.send,
        sources: None,
        origin: None,
        boundaries: 0,
        restores_arm: false,
        above: Saved::default(),
        hidden,
        protected: send.protected.clone(),
        installations: send
            .installations
            .iter()
            .zip(sources)
            .map(|(&(id, _, parent), value)| (id, Some(value.installation(parent))))
            .collect(),
        entrances: Vec::new(),
        detached: Vec::new(),
        payload: None,
    };
    for &f in prior.iter().rev() {
        let code = table(steps, f.owner).unwrap();
        q.probe(send, f, code, steps, 0, &mut rows);
    }
    heads
        .iter()
        .enumerate()
        .map(|(index, &f)| {
            let code = table(steps, f.owner).unwrap();
            let cursor = if index == 0 { start } else { 0 };
            let hit = q.probe(send, f, code, steps, cursor, &mut rows);
            let choice = hit.map(|(k, arm)| (f.owner, k, arm.entry));
            (rows.visible(f.owner), choice)
        })
        .collect()
}

pub(super) fn samples(
    stack: &Stack<Frame>,
    send: &Send,
    request: &Request,
    steps: &[Step],
    start: usize,
) -> String {
    let prior: Vec<_> = request.above.iter().map(Window::first).collect();
    let heads: Vec<_> = stack.delimiters().collect();
    let first = heads
        .iter()
        .find(|f| matches!(f.mode, Mode::Active(_)))
        .map_or(0, |f| f.owner);
    let samples: Vec<_> = signed::probes(first)
        .iter()
        .map(|t| measure(send, request, steps, start, &prior, &heads, t))
        .collect();
    REPORT.with_borrow_mut(|report| {
        let report = report.as_mut().unwrap();
        report.cover("signed retry", !prior.is_empty());
        report.cover("signed changed", samples[0] != samples[1]);
        report.cover("signed duplicate", samples[2] != samples[3]);
        report.cover("signed repaid", samples[3] != samples[4]);
        report.cover("signed coordinates", samples[2] != samples[5]);
    });
    let rows: Vec<_> = samples
        .into_iter()
        .map(|row| {
            let fields: Vec<_> = row
                .into_iter()
                .map(|(open, hit)| match hit {
                    None => format!("({open},none)"),
                    Some(c) => format!("({open},some {c:?})"),
                })
                .collect();
            format!("[{}]", fields.join(","))
        })
        .collect();
    format!("[{}]", rows.join(","))
}
