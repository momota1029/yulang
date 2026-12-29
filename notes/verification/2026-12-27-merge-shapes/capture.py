"""Run in a disposable worktree to record the inputs to the product arm of Classes::merge."""
from pathlib import Path

rows = Path("crates/yu-core/src/effect/nominal/syntax/script/rows")
ports = rows / "product/ports.rs"
shape = rows / "shape.rs"
method = """
    pub(in super::super) fn shared(&self) -> bool {
        self.0.as_ref().is_some_and(|map| Rc::strong_count(map) > 1)
    }
"""
record = """
                let dump = |fields: &product::FieldPorts| {
                    use std::fmt::Write;
                    let mut text = if fields.shared() { "S" } else { "U" }.to_string();
                    for (key, &id) in fields {
                        let top = self.top.get(id) == Some(&true);
                        write!(text, " {id}:{}:", u8::from(top)).unwrap();
                        match key {
                            product::Field::Index(i) => write!(text, "i{i}").unwrap(),
                            product::Field::Name(s) => {
                                text.push('n');
                                for b in s.as_bytes() {
                                    write!(text, "{b:02x}").unwrap();
                                }
                            }
                        }
                    }
                    text
                };
                eprintln!("SHAPES {} {} | {}", self.top.len(), dump(left), dump(&right));
"""
for path, marker, addition in [
    (ports, "impl FieldPorts {", method),
    (shape, "let left = &mut self.products[a];", record),
]:
    text = path.read_text()
    assert text.count(marker) == 1
    path.write_text(text.replace(marker, marker + addition))
