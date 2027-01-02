"""Install counters in a disposable checkout. Never link this into timed binaries."""
from pathlib import Path
import sys

vm = Path(sys.argv[1]) / "crates/yu-core/src/recursive/branch/vm"
rs = vm.with_suffix(".rs")


def patch(path, old, new, n=1):
    s = path.read_text()
    assert s.count(old) == n, old
    path.write_text(s.replace(old, new))


patch(rs, "struct Atom {", "struct Atom {\n    origin: Origin,")
patch(rs, "Self::Atom(Atom { tag: None, value })", "Self::Atom(Atom { tag: None, value, origin: Origin(0, false) })")
patch(rs, "let Self::Atom(Atom {\n", "let Self::Atom(Atom {\n            origin: _,\n", 2)
for signature in ["write_bit(&mut self, bit: bool)", "copy_scalar(&mut self, value: &Value)"]:
    line = f"fn {signature} {{"
    patch(rs, line, line + "\n        if let Self::Atom(a) = self { a.origin = Origin(0, false); }")
patch(rs, "Self::Atom(v) => Some(v),", "Self::Atom(v) => { v.origin.read(); Some(v) },", 3)
patch(vm/"choices.rs", "=> to.copy_scalar(&a.value),", "=> { a.origin.read(); to.copy_scalar(&a.value) },")
patch(vm/"choices.rs", "or_insert_with(|| slot.clone())", "or_insert_with(|| slot.saved())")
patch(vm/"handlers/locals.rs", "entry.insert(cells[i].clone());", "entry.insert(cells[i].saved());")
patch(vm/"handlers.rs", "data: Rc::from(data),", "data: data.iter().map(Slot::saved).collect(),")
patch(vm/"handlers/closure/server.rs", "cells: cells.to_vec().into_boxed_slice(),",
      "cells: cells.iter().map(Slot::saved).collect(),")
patch(vm/"deferred.rs", ".map(|&i| stack.get(i).cloned())", ".map(|&i| stack.get(i).map(Slot::saved))")
patch(rs, "let mut walks = lists::Walks::default();", "let _finish = Finish;\n        let mut walks = lists::Walks::default();")
patch(rs, "pc += run.execute", "SITE.set(pc-1);\n                    pc += run.execute")

for path, dest, src, kind, width in [
    ("select.rs", "dst", "pair[b]", "if self.test.is_some() { 1 } else { 0 }", "self.fields.len()"),
    ("select/rows.rs", "out[0]", "src", "2", "self.width"),
]:
    old = f"{dest}.copy_scalar({src}.scalar(image, inputs)?);"
    chosen = "*src" if src == "src" else src
    output = "dst" if dest == "dst" else "&mut out[0]"
    patch(vm/path, old, old + f"""
        let parent = match {chosen} {{
            Source::Cell(i) => match &inputs[i as usize] {{
                Slot::Atom(a) => a.origin.0,
                _ => unreachable!(),
            }},
            _ => 0,
        }};
        let Slot::Atom(a) = {output} else {{ unreachable!() }};
        a.origin = crate::recursive::branch::vm::Origin::new(
            self.first, {width}, to-self.first, {kind}, parent);""")
with rs.open("a") as f:
    f.write(Path(__file__).with_name("trace.rs").read_text())
