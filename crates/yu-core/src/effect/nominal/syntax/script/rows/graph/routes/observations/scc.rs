//! Capture original seeds, not the joined lower bounds or only the
//! vertices surviving normalization. Lean checks every possible output
//! read, including vertices the client never queries.
use super::*;

pub(in super::super::super) struct Before(Option<(Vec<Vec<Id>>, Vec<Id>)>);

impl Before {
    pub(in super::super::super) fn read(edges: &[Vec<Id>], seeded: &[bool]) -> Self {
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
        after: &[Vec<Id>],
    ) {
        let Some((before, seeds)) = self.0 else {
            return;
        };
        REPORT.with_borrow_mut(|report| {
            let log = report.as_mut().unwrap();
            log.cover(domain, !seeds.is_empty());
            log.cover("scc redirect", roots.iter().enumerate().any(|(i, &r)| i != r));
            log.cover("scc retained edge", after.iter().any(|xs| !xs.is_empty()));
            log.insert(format!(
                "Yulang.UnifiedInference.SccProjection.Kernel.check ⟨#{before:?}, {seeds:?}, #{roots:?}, #{after:?}⟩ = true"
            ));
        });
    }
}
