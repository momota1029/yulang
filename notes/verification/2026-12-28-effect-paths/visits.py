"""Check each selected live set against a full walk in an isolated source export."""
from pathlib import Path

p = Path("crates/yu-core/src/effect/nominal/syntax/script/effects/graph.rs")
src = p.read_text()


def insert(anchor, lines):
    global src
    assert src.count(anchor) == 1
    src = src.replace(anchor, anchor + lines)


insert("if self.graph.walk(&mut live, &mut todo, stop) {", """
                    let count = |s: &[bool]| s.iter().filter(|&&x| x).count();
                    eprintln!("REUSE {} {}", count(&self.live), count(&live));""")
insert("self.visit(&starts);", """
        let full = self.graph.reach(starts.clone());
        assert_eq!(self.live, full);
        eprintln!("FULL {}", full.iter().filter(|&&x| x).count());""")
p.write_text(src)
