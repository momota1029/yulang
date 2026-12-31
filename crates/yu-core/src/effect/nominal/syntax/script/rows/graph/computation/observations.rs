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

fn transfers(g: &Graph) -> Vec<(Id, &[Id])> {
    let mut edges: Vec<_> = g.rows.transfers().collect();
    edges.sort_unstable();
    edges
}

fn table<K: Ord, V, S>(map: &HashMap<K, V, S>) -> Vec<(&K, &V)> {
    let mut rows: Vec<_> = map.iter().collect();
    rows.sort_unstable_by_key(|x| x.0);
    rows
}

impl Evidence {
    pub(super) fn record(&mut self, b: &Boundary, g: &Graph) {
        REPORT.with_borrow_mut(|report| {
            let lines = report.as_mut().unwrap();
            let tails: Vec<_> = table(&b.tails).into_iter().map(|p| p.0).collect();
            let forwarded: Vec<_> = transfers(g)
                .into_iter()
                .filter(|(i,_)| g.local_links(*i, &b.tails).is_some())
                .collect();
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
            let check = if g.receiver_slots.is_empty() {
                "Yulang.ConsumerPlans.check".to_owned()
            } else {
                let mut slots: Vec<_> = g.receiver_slots.iter().copied().collect();
                slots.sort_unstable();
                format!(
                    "Yulang.ReceiverScope.check {:?} {slots:?}",
                    transfers(g)
                )
            };
            self.group = Some(lines.group(format!(
                "{check} ⟨{data}, [{}], [{}], {handled:?}⟩",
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

// The selection check uses the untranslated forwarding graph. The rows
// checked for each edit are the exact inputs, the new join and its calls.
pub(super) struct Split {
    ports: String,
    forwarded: String,
    slots: Vec<Id>,
    calls: std::collections::BTreeMap<Id, (String, Option<String>)>,
    visits: std::collections::BTreeMap<Id, Vec<Id>>,
}

fn call(g: &Graph, i: Id) -> String {
    g.calls.get(&i).map_or_else(
        || "none".into(),
        |(r, m)| format!("some ({r}, {})", grant(m)),
    )
}

impl Split {
    pub(super) fn start(g: &Graph, order: Vec<Id>) -> Self {
        Self {
            ports: format!(
                "{} {:?} {order:?}",
                routes::observations::ports::full(g),
                g.members
            ),
            forwarded: format!("{:?}", transfers(g)),
            slots: {
                let mut slots: Vec<_> = g.receiver_slots.iter().copied().collect();
                slots.sort_unstable();
                slots
            },
            calls: g
                .calls
                .iter()
                .filter(|(_, (r, _))| g.forwarding(*r).is_some())
                .map(|(&i, (r, m))| {
                    (
                        i,
                        (format!("⟨{i}, {r}, {}, {:?}⟩", grant(m), &g.rows[i]), None),
                    )
                })
                .collect(),
            visits: Default::default(),
        }
    }

    pub(super) fn visit(&mut self, receiver: Id, at: Id) {
        self.visits.entry(receiver).or_default().push(at);
    }

    pub(super) fn fork(&mut self, g: &Graph, site: Id, shared: Id) {
        let branches: Vec<_> = g.rows[site]
            .iter()
            .map(|&i| format!("({:?}, {})", &g.rows[i], call(g, i)))
            .collect();
        let edit = format!(
            "some ⟨{shared}, {:?}, {}, {:?}, {}, [{}]⟩",
            &g.rows[site],
            call(g, site),
            &g.rows[shared],
            call(g, shared),
            branches.join(", ")
        );
        assert!(self.calls.get_mut(&site).unwrap().1.replace(edit).is_none());
    }

    pub(super) fn finish(self, cache: &HashMap<Id, Vec<Id>>) {
        let reports: Vec<_> = self
            .visits
            .into_iter()
            .map(|(r, order)| (r, order, &cache[&r]))
            .collect();
        let forked = self.calls.values().any(|(_, edit)| edit.is_some());
        let entries: Vec<_> = self
            .calls
            .into_values()
            .map(|(site, edit)| format!("({site}, {})", edit.as_deref().unwrap_or("none")))
            .collect();
        REPORT.with_borrow_mut(|r| {
            let lines = r.as_mut().unwrap();
            lines.cover("consumer fork", forked);
            lines.cover("shared search", entries.len() > reports.len());
            lines.insert(format!(
                "Yulang.ReceiverScope.split {} {:?} {} {reports:?} [{}] = true",
                self.ports,
                self.slots,
                self.forwarded,
                entries.join(", ")
            ));
        });
    }
}

// Read both adjacency tables after inserting the strict alternatives.
// From the unfiltered private thunk ports Lean identifies the functions
// that need an extra row and the fresh index allocated to each one.
pub(in super::super) fn defaults(g: &Graph, ports: &[Id], base: Id) {
    REPORT.with_borrow_mut(|report| {
        let Some(lines) = report else { return };
        let arrows: Vec<_> = g
            .ports
            .iter()
            .enumerate()
            .filter_map(|(i, p)| {
                let a = p.arrow_in(i, &g.arrows, &g.wide_arrows)?;
                Some((i, (a.input, a.output, a.latent)))
            })
            .collect();
        let rows: Vec<_> = g
            .rows
            .iter()
            .enumerate()
            .filter(|(_, xs)| !xs.is_empty())
            .collect();
        let n = g.rows.len();
        lines.cover("strict default", n > base);
        lines.insert(format!(
            "Yulang.ReceiverScope.defaults {arrows:?} {ports:?} {base} {n} {rows:?} {:?} = true",
            transfers(g)
        ));
    });
}
