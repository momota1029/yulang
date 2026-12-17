//! One report per projected boundary, shared by all symbolic origins.
//! Preserve empty forwarding rows: their absence denotes a strict endpoint.
use super::super::super::computation::observations::grant;
use super::*;
use crate::recursive::branch::handlers::observations::REPORT;
use std::{cell::RefCell, rc::Rc};

pub(super) fn active() -> bool {
    REPORT.with_borrow(Option::is_some)
}

#[derive(Default)]
pub(in super::super) struct Evidence {
    pub(super) reports: Vec<(Id, Vec<Id>, Vec<Id>, bool)>,
    pub(super) sites: Vec<(Id, Id)>,
    pub(super) visits: Vec<(Id, Vec<Id>)>,
    pub(super) order: Vec<Id>,
    pub(super) reached: RefCell<Vec<Id>>,
    group: Option<Rc<str>>,
}

fn table<K: Ord, V>(map: &HashMap<K, V>) -> Vec<(&K, &V)> {
    let mut rows: Vec<_> = map.iter().collect();
    rows.sort_unstable_by_key(|x| x.0);
    rows
}

impl Evidence {
    pub(super) fn record(&mut self, b: &Boundary, g: &Graph) {
        REPORT.with_borrow_mut(|report| {
            let lines = report.as_mut().unwrap();
            let tails: Vec<_> = table(&b.tails).into_iter().map(|p| p.0).collect();
            let forwarded = table(&g.forwarded);
            let mut calls = Vec::new();
            let mut masks = Vec::new();
            for (site, (receiver, mask)) in table(&g.calls) {
                calls.push((site, receiver));
                masks.push(format!("({site}, {})", grant(mask)));
            }
            let consumers = table(&b.consumers);
            let rows: Vec<_> = g.rows.iter().enumerate().filter(|(_, xs)| !xs.is_empty()).collect();
            let inputs = table(&b.inputs);
            let r = &b.through;
            let starts = table(&r.starts);
            let next = table(&r.next);
            let live: Vec<_> = (0..r.live.len()).filter(|&i| r.live(i)).collect();
            let data = format!(
                "⟨{tails:?}, {forwarded:?}, {calls:?}, {:?}, {:?}, {consumers:?}, {rows:?}, {:?}, {starts:?}, {next:?}, {:?}, {live:?}, {inputs:?}⟩",
                self.reports, self.sites, self.visits, self.order
            );

            let contracts: Vec<_> = tails.iter()
                .filter_map(|row| Some(format!("({row}, {})", grant(&g.contract(**row)?.permission))))
                .collect();
            let handled = table(&g.handled);
            lines.cover("relayed input", !next.is_empty());
            lines.cover("target alternatives", self.reports.iter().any(|r| r.2.len() > 1));
            lines.cover("target bypass", self.reports.iter().any(|r| r.3 && !r.2.is_empty()));
            lines.cover("consumer cut", !consumers.is_empty());
            lines.cover("empty receiver input", inputs.iter().any(|(_, xs)| xs.is_empty()));
            self.group = Some(lines.group(format!(
                "Yulang.ConsumerPlans.check ⟨{data}, [{}], [{}], {handled:?}⟩",
                masks.join(", "), contracts.join(", ")
            )));
        });
    }

    pub(in super::super) fn origin(&self, from: Id, reached: &HashSet<Id>) -> Origin {
        let order = self.reached.take();
        let mut sites: Vec<_> = reached.iter().copied().collect();
        sites.sort_unstable();
        Origin {
            group: self.group.as_ref().unwrap().clone(),
            start: format!("⟨{from}, {order:?}, {sites:?}, "),
        }
    }
}

pub(in super::super) struct Origin {
    group: Rc<str>,
    start: String,
}

impl Origin {
    pub(in super::super) fn absent(&self) {
        REPORT.with_borrow_mut(|r| {
            r.as_mut()
                .unwrap()
                .project(&self.group, format!("{}none⟩", self.start));
        });
    }

    pub(in super::super) fn plan(
        &self,
        lines: &mut crate::recursive::branch::handlers::observations::Report,
        trace: String,
    ) {
        lines.project(&self.group, format!("{}some {trace}⟩", self.start));
    }
}
