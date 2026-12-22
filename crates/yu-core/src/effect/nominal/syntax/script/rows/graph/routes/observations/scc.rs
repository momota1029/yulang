//! Capture original seeds, not the joined lower bounds or only the
//! vertices surviving normalization. Lean checks every possible output
//! read, including vertices the client never queries.
use super::super::super::Bound as Lower;
use super::*;
use crate::interval::Base;
use crate::recursive::branch::Union;

pub(in super::super::super) struct Pass {
    key: Rc<str>,
    input: String,
    before: Vec<Predecessors>,
    seeds: Vec<Id>,
}

pub(in super::super::super) fn lower(b: Lower) -> String {
    let mut bits = 0u8;
    let mut encoded = Union::NEVER;
    for atom in [Base::Int, Base::Bool, Base::Str, Base::Rat, Base::Float] {
        if b.scalars.contains(atom) {
            bits |= 1 << atom as u8;
            encoded = encoded.join(Union::atom(atom));
        }
    }
    assert_eq!(encoded, b.scalars);
    format!("⟨{bits},{},{}⟩", b.unit, b.range)
}

pub(in super::super::super) struct Before(Option<(Vec<Predecessors>, Vec<Id>)>);

impl Before {
    pub(in super::super::super) fn read(edges: &[Predecessors], seeded: &[bool]) -> Self {
        Self(REPORT.with_borrow(|report| {
            report.as_ref()?;
            assert_eq!(edges.len(), seeded.len());
            let seeds = seeded
                .iter()
                .enumerate()
                .filter_map(|(i, &input)| input.then_some(i))
                .collect();
            Some((edges.to_vec(), seeds))
        }))
    }

    pub(in super::super::super) fn check(
        self,
        domain: &'static str,
        roots: &[Id],
        after: &[Predecessors],
        values: Option<&Graph>,
    ) -> Option<Rc<Pass>> {
        let (before, seeds) = self.0?;
        REPORT.with_borrow_mut(|report| {
            let log = report.as_mut().unwrap();
            log.cover(domain, !seeds.is_empty());
            log.cover(
                "scc redirect",
                roots.iter().enumerate().any(|(i, &r)| i != r),
            );
            log.cover("scc retained edge", after.iter().any(|xs| !xs.is_empty()));
            let trace = format!("⟨#{before:?}, {seeds:?}, #{roots:?}, #{after:?}⟩");
            log.insert(format!(
                "Yulang.UnifiedInference.SccProjection.Kernel.check {trace} = true"
            ));
            let (check, input) = if let Some(g) = values {
                let bounds = g
                    .ports
                    .iter()
                    .map(|p| lower(p.lower))
                    .collect::<Vec<_>>()
                    .join(",");
                ("checkValues", format!("{trace} #[{bounds}]"))
            } else {
                ("checkRows", trace)
            };
            let key = log.group(format!(
                "Yulang.UnifiedInference.SccProjection.Measured.{check} {input}"
            ));
            Some(Rc::new(Pass {
                key,
                input,
                before,
                seeds,
            }))
        })
    }
}

impl Pass {
    pub(in super::super::super) fn structural(&self, g: &Graph, view: String, sample: String) {
        REPORT.with_borrow_mut(|report| {
            let Some(log) = report else { return };
            log.cover("structural read", true);
            // Calls and per-operation probes can leave the row graph
            // intact even though the value graph has been reduced.
            let rows = g.replay.as_ref().and_then(|r| r.row_reads.as_ref());
            let trace = rows.map_or_else(
                || {
                    assert!(g.row_roots.is_empty());
                    let ids: Vec<_> = (0..g.rows.len()).collect();
                    format!("⟨#{0:?}, {ids:?}, #{ids:?}, #{0:?}⟩", g.rows)
                },
                |r| r.input.clone(),
            );
            log.cover("uncondensed row read", rows.is_none());
            let group = log.group(format!(
                "Yulang.UnifiedInference.SccProjection.Structural.Replay.check {} {trace} {view}",
                self.input
            ));
            log.project(&group, sample);
        });
    }

    fn record(
        &self,
        source: Id,
        mut entries: Vec<Triple>,
        visited: &[Id],
        ids: &[Id],
        bound: Option<Lower>,
    ) -> Option<String> {
        entries.sort_unstable();
        let unseeded = entries
            .iter()
            .any(|&(i, _, _)| self.seeds.binary_search(&i).is_err());
        let mut original = Vec::new();
        let mut same = true;
        // Only preserved seeds have a path equivalence for free. Replay
        // the original region when a later registration introduces a new source.
        if unseeded {
            visit(source, |i| &self.before[i], |i| original.push(i));
            let expected: BTreeSet<_> = entries
                .iter()
                .filter(|e| original.contains(&e.0))
                .map(|e| e.2)
                .collect();
            same = expected.iter().copied().eq(ids.iter().copied());
        }
        let query = format!("⟨{source}, {entries:?}, {visited:?}, {original:?}, {ids:?}, {same}⟩");
        REPORT.with_borrow_mut(|report| {
            let log = report.as_mut()?;
            log.cover("unseeded read", unseeded);
            log.cover("changed read", !same);
            let data = if let Some(b) = bound {
                log.cover("scalar read", true);
                format!("({query}, {})", lower(b))
            } else {
                log.cover("origin read", true);
                query
            };
            log.project(&self.key, data.clone());
            Some(data)
        })
    }
}

pub(in super::super::super) fn scalar(
    g: &Graph,
    i: Id,
    sources: &HashMap<Id, Vec<Id>>,
    values: &HashMap<Id, Vec<Id>>,
    visited: &[Id],
    vars: &[Id],
    bound: Lower,
) -> Option<String> {
    let pass = g.replay.as_ref()?.scalar_reads.as_ref()?;
    let mut entries = Vec::new();
    assert_eq!(sources.len(), values.len());
    for (&slot, names) in values {
        let sites = &sources[&slot];
        assert_eq!(sites.len(), names.len());
        entries.extend(sites.iter().zip(names).map(|(&s, &x)| (s, slot, x)));
    }
    // A projection of (x, x+x) must include an actual read of x
    // while the derived carrier is registered but outside its region.
    if !vars.is_empty()
        && g.operators.iter().any(|&(carrier, _, op)| {
            op != Arithmetic::Div
                && entries
                    .iter()
                    .any(|&(s, slot, _)| s == carrier && !visited.contains(&slot))
        })
    {
        REPORT.with_borrow_mut(|r| {
            if let Some(log) = r {
                log.cover("separate carrier", true);
            }
        });
    }
    pass.record(i, entries, visited, vars, Some(bound))
}

pub(in super::super::super) fn row(
    g: &Graph,
    i: Id,
    tails: &HashMap<Id, Vec<Id>>,
    visited: &[Id],
    origins: &[Id],
) -> Option<String> {
    let replay = g.replay.as_ref()?;
    replay.scalar_reads.as_ref()?;
    let mut entries: Vec<_> = tails
        .iter()
        .flat_map(|(&slot, names)| names.iter().map(move |&s| (s, slot, s)))
        .collect();
    if let Some(pass) = replay.row_reads.as_ref() {
        pass.record(i, entries, visited, origins, None)
    } else {
        entries.sort_unstable();
        Some(format!(
            "⟨{i}, {entries:?}, {visited:?}, [], {origins:?}, true⟩"
        ))
    }
}

pub(in super::super::super) fn paths(g: &Graph) -> String {
    format!(
        "{:?},{:?},{:?},{:?}",
        raw::forwarded(g),
        raw::next(g),
        raw::handled(g),
        raw::cells(g)
    )
}
