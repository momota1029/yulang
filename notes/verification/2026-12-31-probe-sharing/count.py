"""Insert work counters only in a disposable checkout of either revision."""
from pathlib import Path
import sys

base = Path(sys.argv[1]) / "crates/yu-core/src/effect/nominal/syntax/script/rows"


def sub(file, key, val):
    p = base / file
    s = p.read_text()
    assert s.count(key) == 1, key
    p.write_text(s.replace(key, key + "\n" + val))


def count(file, line, name, receiver="self"):
    sub(file, line, f'{receiver}.count_phase("{name}");')


count("graph/sites.rs", "fn snapshot(&mut self) -> Self {", "snapshot")
count("graph.rs", "fn probe(&mut self) -> Self {", "probe")
count("graph.rs", "// include_default can introduce new structural bounds between", "align")
count("defaults.rs", "let mut open = self.snapshot();", "open")
candidate = "decision_probe()" in (base / "defaults.rs").read_text()
probe_fn = "decision_probe" if candidate else "probe"
count("defaults.rs", f"let mut probe = self.{probe_fn}();", "omit")
count("source/handler.rs", f"let mut solved = g.{probe_fn}();", "body", "g")
cut = "graph/default_shapes.rs"
if candidate:
    count("graph.rs", "fn finish_values_from(&mut self, mut initial: UpperDelta) -> Option<bool> {", "values")
    count(cut, "if self.check_leaf_cut(&mut closed) {", "leaf")
    count(cut, "let mut affected = vec![false; self.ports.len()];", "attempt")
    sub(cut, "fn install(self, g: &mut Graph) -> UpperDelta {", r"""
        // Same pop order and meet as Graph::send_upper, without modifying the graph.
        let sweep = |mut caps: Vec<Option<Bound>>, mut stack: Vec<Id>| {
            let mut edges = 0;
            while let Some(t) = stack.pop() {
                for &s in &g.ports[t].before {
                    edges += 1;
                    let changed = Port::meet(caps[s], caps[t]);
                    if changed != caps[s] {
                        caps[s] = changed;
                        stack.push(s);
                    }
                }
            }
            (caps, edges)
        };
        let cold = (0..g.ports.len()).filter(|&i|
            g.ports[i].upper.is_some() && !g.ports[i].before.is_empty()).collect();
        let mut warm = self.delta.0.clone().unwrap();
        warm.sort_unstable();
        warm.dedup();
        let (reference, full) = sweep(g.ports.iter().map(|p|p.upper).collect(), cold);
        let (actual, sparse) = sweep(self.caps.clone(), warm);
        assert_eq!(actual, reference);
        eprintln!("EXTEND {full} {sparse}");
    """)
else:
    count("graph.rs", "fn finish_values(&mut self) -> Option<bool> {", "values")
    count(cut, "if self.check_leaf_cut() {", "leaf")
    count(cut, "let mut order = vec![Order::Child; self.ports.len()];", "attempt")
count(cut, "aligned.defaults.clear();", "resumed")
probe = Path("notes/verification/2026-12-31-propagation/probe.rs").read_text()
p = base / "graph.rs"
p.write_text(p.read_text() + r"""
impl Graph {
    pub(super) fn count_phase(&self, tag:&str) {
        eprintln!("COUNT {tag} {} {}", self.ports.len(), self.pending.len());
    }
}
#[test]
fn count_sources() {
    use crate::effect::nominal::syntax::Prelude;
    use std::{sync::Arc, path::Path, fs};
""" + probe[probe.index("fn overlap"):probe.index("fn main()")] + """
    let lib = Prelude::standard().unwrap();
    std::env::set_current_dir(concat!(env!("CARGO_MANIFEST_DIR"),"/../..")).unwrap();
""" + probe[probe.index('    let mut inputs:'):probe.index('    let broad =')] + """
    inputs.extend((0..3).map(|i| (None, wide(i).into())));
    inputs.push((None, distinct('[', ']').into()));
    inputs.push((None, distinct('(', ')').into()));
    for (i,(file,src)) in inputs.into_iter().enumerate(){
        eprintln!("CASE {i}");
        let _ = lib.check_at(src,file,true).unwrap();
    }
}
""")
