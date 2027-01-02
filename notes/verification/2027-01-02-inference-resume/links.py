"""Add endpoint observations to the dot trace, in an instrumented archive only."""
from pathlib import Path
import sys

root = Path(sys.argv[1]).resolve(strict=True)
assert not any((p / '.git').exists() for p in (root,*root.parents))
rows = root / 'crates/yu-core/src/effect/nominal/syntax/script/rows'


def add(file, anchor, body):
    p = rows / (file+'.rs')
    s = p.read_text()
    assert s.count(anchor) == 1
    p.write_text(s.replace(anchor, anchor + '\n        if crate::dot_spans::detail() {\n' + body + '\n        }'))


add("graph/default_shapes", 'pub(super) fn observe(&mut self, g: &Graph, shapes: &shape::Classes) {', """
    let kind = |id| match shapes.head(id) {
        shape::Shape::Unknown => "leaf",
        shape::Shape::Conflict => "conflict",
        shape::Shape::Product(_) => "product",
        shape::Shape::Variant(_) => "variant",
        shape::Shape::List(_) => "list",
        shape::Shape::Arrow(_,_) => "arrow",
    };
    eprintln!("OBSERVE {} {} {} {} {} {}", self.ports, g.ports.len(), g.defaults.len(), g.pending.len(),
        g.shared.values.len(), g.elements.len());
    for d in &g.defaults {
        let has = g.pending.contains(&(d.from, d.to));
        let left = shapes.representative(d.from);
        let right = shapes.representative(d.to);
        eprintln!("LINK {} {} {} {} {} {} {}", d.from, d.to, kind(d.from), kind(d.to), left, right, has as u8);
    }
""")
add('graph/default_shapes', 'let reads = open.default_reads(&self.tuple_reads);', """
    eprintln!("CONT {} {} {} {} {} {} {}", open.defaults.len(), self.pending.len(), self.product_bounds.len(),
        self.tuple_reads.len(), self.ports.len(), self.indexed_writes.len(), aligned.is_some() as u8);
""")
add('graph/default_shapes', 'self.include_default(&open, link, &reads);', """
    eprintln!("ADD {} {} {} {} {}",link.from,link.to,self.pending.len()-initial,self.product_bounds.len(),
        self.product_bounds.get(&link.to).is_some_and(|ids|ids.contains(&link.from)) as u8);
""")
