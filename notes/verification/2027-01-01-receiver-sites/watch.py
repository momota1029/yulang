"""Read only the solved value edges. Check both insertion orders of sites and edges."""
from pathlib import Path
import sys

tree = Path(sys.argv[1]).resolve()
assert not any((p / ".git").exists() for p in (tree, *tree.parents))
rows = tree / "crates/yu-core/src/effect/nominal/syntax/script/rows"
h = rows / "source/handler.rs"
code = h.read_text()
needle = "let wave = receivers::Wave::new("
assert code.count(needle) == 1
h.write_text(code.replace(needle, r'''
        let roots: Vec<_> = dots.iter().filter(|dot| pre.contains_key(&dot.result))
            .map(|dot| dot.value).collect();
        if !roots.is_empty() {
            solved.verify_receivers(&roots, visit, pass);
        }
        '''+needle))

with (rows / "graph.rs").open("a") as f:
    f.write(r'''
impl Graph {
    pub(super) fn verify_receivers(&self, roots: &[Id], body: usize, pass: usize) {
        use std::collections::HashSet;

        let n = self.ports.len();
        let mut waiting = vec![HashSet::<usize>::new(); n];
        let mut edges = vec![Vec::<Id>::new(); n];
        let mut answer = vec![Bound::NEVER; roots.len()];
        let mut pending = vec![];
        let mut marked = HashSet::new();
        let mut flush = |pending: &mut Vec<(Id,usize)>, edges: &[Vec<Id>],
                         waiting: &mut [HashSet<usize>]| {
            while let Some((a, site)) = pending.pop() {
                if waiting[a].insert(site) {
                    marked.insert((a,site));
                    answer[site] = answer[site].join(self.ports[a].lower);
                    pending.extend(edges[a].iter().map(|&p|(p,site)));
                }
            }
        };
        // Every other root arrives before the edges. The remaining
        // roots arrive last, including aliases of earlier roots.
        for (site,&root) in roots.iter().enumerate().step_by(2) {
            pending.push((root,site));
        }
        flush(&mut pending,&edges,&mut waiting);
        for b in 0..n {
            for &a in self.before[b].iter() {
                edges[b].push(a);
                pending.extend(waiting[b].iter().map(|&site| (a,site)));
                flush(&mut pending,&edges,&mut waiting);
            }
        }
        for (site,&root) in roots.iter().enumerate().skip(1).step_by(2) {
            pending.push((root,site));
        }
        flush(&mut pending,&edges,&mut waiting);
        let mut expected = HashSet::new();
        let mut facts = self.receiver_facts();
        let mut nonlocal = 0;
        let mut changed = 0;
        for (site,&root) in roots.iter().enumerate() {
            let mut has_other = false;
            let lower = self.receiver_evidence(root, |a| {
                expected.insert((a,site));
                has_other |= a != root;
            });
            assert!(answer[site] == lower && lower == facts.bound(root));
            nonlocal += has_other as usize;
            changed += (lower != self.ports[root].lower.join(Bound::NEVER)) as usize;
        }
        assert_eq!(marked,expected);
        let distinct = waiting.iter().filter(|s| !s.is_empty()).count();
        eprintln!("A {body} {pass} {} {} {} {nonlocal} {changed}",roots.len(),marked.len(),distinct);
    }
}
''')
