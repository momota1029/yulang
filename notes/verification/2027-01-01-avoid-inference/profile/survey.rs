// Diagnostic-only counters compiled in the disposable archive.
use super::*;
use std::fmt::Write as _;
use std::panic::Location;
use std::sync::atomic::{AtomicUsize, Ordering};

pub(super) fn issued(site: &Location<'_>) -> usize {
    static NEXT: AtomicUsize = AtomicUsize::new(1);
    let id = NEXT.fetch_add(1, Ordering::Relaxed);
    eprintln!("P {site} {id}");
    id
}

const DOMAIN: u32 = 1;
const RESULT: u32 = 2;
const DIRECT: u32 = 4;
const FIELD: u32 = 8;
const ITEM: u32 = 16;
const PAYLOAD: u32 = 32;
const PUBLIC: u32 = 64;
const ROLE: u32 = 128;
const DEFAULT: u32 = 256;
const COLUMN: u32 = 512;
const DISPATCH: u32 = 1024;
const DIAGNOSTIC: u32 = 2048;
const BINDING: u32 = 4096;
const FLAG: u32 = 8192;
const NUMBER: u32 = 16384;

impl Graph {
    pub(in super::super) fn survey(&self, stage: &str) {
        let mut marks = vec![0u32; self.ports.len()];
        for (_, a) in self.arrows.iter() {
            marks[a.input] |= DOMAIN;
            marks[a.output] |= RESULT;
        }
        for (_, a) in self.direct.stages.iter() {
            marks[a.input] |= DOMAIN | DIRECT;
            if let Some(output) = a.output.value() {
                marks[output] |= RESULT | DIRECT;
            }
        }
        for fields in self.products.values() {
            for &i in fields.values() {
                marks[i] |= FIELD;
            }
        }
        for &owner in self.list_heads.values() {
            if let Some(i) = self.list_center(owner) {
                marks[i] |= ITEM;
            }
        }
        for (_, i) in self.variants.values() {
            marks[*i] |= PAYLOAD;
        }
        for &i in self.members.iter().chain(&self.projections).chain(&self.environment) {
            marks[i] |= PUBLIC;
        }
        for (i, selector, j) in &self.elements {
            marks[*i] |= ROLE;
            marks[*j] |= ROLE;
            if let Some(s) = selector {
                marks[s.port] |= ROLE;
            }
        }
        for &(i, j, _) in &self.operators {
            marks[i] |= ROLE;
            marks[j] |= ROLE;
        }
        for &(i, j, _) in &self.comparisons {
            marks[i] |= ROLE;
            marks[j] |= ROLE;
        }
        for &(i, _) in &self.displays {
            marks[i] |= ROLE;
        }
        for d in &self.defaults {
            marks[d.from] |= DEFAULT;
            marks[d.to] |= DEFAULT;
        }
        for site in self.column_sites.iter().chain(&self.reference_centers) {
            for i in site.observed_ports() {
                marks[i] |= COLUMN;
            }
        }
        for i in self.dispatch.survey_ports() {
            marks[i] |= DISPATCH;
        }
        for &(i, _) in &self.origins.direct_demands {
            marks[i] |= DIAGNOSTIC;
        }
        for &(i, j, _) in &self.origins.calls_at {
            marks[i] |= DIAGNOSTIC;
            marks[j] |= DIAGNOSTIC;
        }
        for &i in self.computations.keys().chain(self.grants.keys()).chain(self.opened.keys())
            .chain(&self.live).chain(&self.weak_names).chain(self.named_values.keys())
        {
            marks[i] |= BINDING;
        }

        // Count incidence, not reachability. Log pending edges at solve entry
        // and the surviving before relation at the bounds check.
        let mut degrees = vec![(0usize, 0usize); marks.len()];
        let mut count = |(s, t): (Id, Id)| {
            degrees[s].1 += 1;
            degrees[t].0 += 1;
        };
        if stage == "solve" {
            self.pending.iter().copied().for_each(&mut count);
        } else {
            self.before.edges().for_each(&mut count);
        }
        let mut log = String::new();
        writeln!(log, "Q {stage} {} {} {}", marks.len(), self.probing as u8,
                 self.decision_only as u8).unwrap();
        for (i, p) in self.ports.iter().enumerate() {
            let head = if p.arrow.is_some() {
                'A'
            } else if p.has_product() {
                'P'
            } else if p.item.is_some() {
                'L'
            } else if p.has_variant() {
                'V'
            } else {
                'S'
            };
            if p.needs_arrow() || p.block_document() || p.annotated() || p.dividing()
                || p.branch_join() || p.list_pin() || p.explicit_item_reads_only()
                || p.literal_center() || p.joined_items() || p.top_skeleton()
                || p.written_scalar_result.is_some()
            {
                marks[i] |= FLAG;
            }
            if p.closed_number.is_some() {
                marks[i] |= NUMBER;
            }
            let lower = u8::from(p.lower != Bound::NEVER) | (u8::from(p.top()) << 1);
            let (ins, outs) = degrees[i];
            writeln!(log, "F {} {head} {lower} {} {ins} {outs} {}", p.survey_id,
                     p.upper.is_some() as u8, marks[i]).unwrap();
        }
        eprint!("{log}");
    }
}
