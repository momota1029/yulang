"""Locate merge sites by the range of slots allocated for each arm."""
import sys
from pathlib import Path

src = Path(sys.argv[1])/"crates/yu-core/src/effect/nominal/syntax/script"
for path, line, name in [
    ("control.rs","value = self.merge(test, yes, value, n)?;", "if"),
    ("control.rs","value = self.merge(test, yes, value, site)?;", "guard"),
    ("patterns.rs","result = self.merge(test, value, result, block)?;", "pattern"),
    ("effects/escape.rs","result = self.merge(test, value, result, site)?;", "symbol"),
]:
    p = src/path
    text = p.read_text()
    assert text.count(line)==1
    decl = line.split()[0]
    text = text.replace(line, f'''let start = self.cells.len();
        {line}
        if self.cells.len()-start>=4 {{
            let shape=match &{decl} {{
               Data::Record(owner,fields)=>format!("record.{{:?}}.{{}}",owner,fields.len()),
               Data::Tuple(xs)=>format!("tuple.{{}}",xs.len()),
               _=>"other".into(),
            }};
            eprintln!("range {{start}} {{}} {name} {{shape}}", self.cells.len()-start);
        }}''')
    p.write_text(text)
