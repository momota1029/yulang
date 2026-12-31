//! Keep both actual traversals. The first stops at distinct formals,
//! the second walks the intermediate adjacency built from those stops.
use super::*;
use std::collections::BTreeMap;

#[derive(Default)]
pub(in super::super::super) struct Routes {
    first: BTreeMap<Id, Vec<Id>>,
    second: BTreeMap<Id, Vec<Id>>,
}

impl Routes {
    pub(in super::super::super) fn first(&mut self, to: Id, i: Id) {
        self.first.entry(to).or_default().push(i);
    }

    pub(in super::super::super) fn second(&mut self, to: Id, i: Id) {
        self.second.entry(to).or_default().push(i);
    }

    pub(in super::super::super) fn finish(
        self,
        g: &Graph,
        params: &LexicalPorts,
        routes: &[CallbackRoute],
    ) {
        REPORT.with_borrow_mut(|report| {
            let Some(lines) = report else { return };
            let mut inputs: Vec<_> = params.values().copied().collect();
            inputs.sort_unstable();
            let actions: Vec<_> = inputs.iter().copied()
                .filter(|i| g.computations.contains_key(i)).collect();
            let formals: Vec<_> = inputs.iter().filter_map(|&i| Some(g.arrow_at(i)?.latent))
                .collect::<BTreeSet<_>>().into_iter().collect();
            let row = |name: &String| g.arrow_at(*params.get(name).unwrap()).unwrap().latent;
            let mut output: Vec<_> = routes.iter().map(|r| {
                let direct: Vec<_> = r.direct.iter().map(row).collect();
                let sources: Vec<_> = r.sources.iter().map(row).collect();
                (row(&r.name), direct, sources)
            }).collect();
            output.sort_unstable();
            let forward = raw::forwarded(g);
            let first: Vec<_> = self.first.into_iter().collect();
            let second: Vec<_> = self.second.into_iter().collect();
            lines.cover("indirect route", output.iter().any(|(_, d, s)| d.len() < s.len()));
            lines.insert(format!(
                "Yulang.FormalRoutes.check {inputs:?} {actions:?} {formals:?} {forward:?} {first:?} {second:?} {output:?} = true"
            ));
        });
    }
}
