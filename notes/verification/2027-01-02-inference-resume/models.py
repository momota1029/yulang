"""Log successful and rejected builds and the first directly seeded default in each."""
from pathlib import Path
import sys

p = Path(sys.argv[1]).resolve(strict=True)
assert not any((d/'.git').exists() for d in (p,*p.parents))
graph = p/'crates/yu-core/src/effect/nominal/syntax/script/rows/graph'
def replace(name, s, t):
    f = graph/(name+'.rs')
    old = f.read_text()
    assert old.count(s) == 1, s
    f.write_text(old.replace(s, t))


replace('envelope','        let mut shapes = g.initial_shapes();', '''
        if crate::dot_spans::detail() {
            let mut why = "none";
            let mut inspected = 0;
            for d in &g.defaults {
                inspected += 1;
                if !d.thunk && d.missing.is_none() {
                    if !g.leaf(d.from) {why="from"; break;}
                    if !g.leaf(d.to) {why="to"; break;}
                }
            }
            eprintln!("BUILD {} {} {} {} {} {}", why, g.ports.len(),g.pending.len(),g.elements.len(),g.defaults.len(),inspected);
        }
        let mut shapes = g.initial_shapes();''')
replace('envelope', '        if !g.covers_queries(&shapes) {', '''
        if crate::dot_spans::detail() { eprintln!("QUERIES"); }
        if !g.covers_queries(&shapes) {''')
replace('envelope','        tests::observe();','''        tests::observe();
        if crate::dot_spans::detail() { eprintln!("ACCEPT"); }''')
replace('default_shapes', '        let mut scratch = inputs::Inputs::default();','''
        if crate::dot_spans::detail() {
            let mut targets = std::collections::BTreeSet::new();
            for d in &self.defaults {if d.from!=d.to {targets.insert(d.to);}}
            let mut max_row = 0;
            let mut small = 0;
            for &t in &targets {
                let mut sources: std::collections::BTreeSet<_> = self.before[t].iter().copied().collect();
                let old = sources.len();
                sources.extend(base.pending.range(..initial).filter_map(|&(a,b)| (b==t).then_some(a)));
                if sources.len()==old {small+=1;}
                sources.extend(self.defaults.iter().filter_map(|d| (d.from!=t && d.to==t).then_some(d.from)));
                max_row = max_row.max(sources.len());
            }
            eprintln!("REPLAY {} {} {} {} {} {}",self.ports.len(), initial, self.defaults.len(), targets.len(), max_row, small);
        }
        let mut scratch = inputs::Inputs::default();''')
