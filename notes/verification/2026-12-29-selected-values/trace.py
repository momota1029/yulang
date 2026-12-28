"""Trace the column plan before and after assigning a representation."""
from pathlib import Path
p = Path("crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/lower.rs")
s = p.read_text()


def insert(key, data):
    global s
    assert s.count(key) == 1
    s = s.replace(key, key + "\n" + data)


insert("let selecting = seeds.is_empty() && plan.code.tuple;",
       '        if selecting { eprintln!("PLAN {:?}", plan.code); }')
insert("if self.kind(a) != self.kind(b) {", """                        eprintln!("JOIN unequal {dst} {:?} {:?} {:?} {:?}",
                                  self.kind(a), self.nodes[a as usize].op,
                                  self.kind(b), self.nodes[b as usize].op);""")
p.write_text(s)
p = p.parent.parent / "lanes.rs"
s = p.read_text().replace("enum Kind {", "#[derive(Debug)]\nenum Kind {")
p.write_text(s)
