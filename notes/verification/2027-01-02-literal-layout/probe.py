"""Count actual reads by body and value kind in a disposable unoptimized build."""
from pathlib import Path
import sys

src = Path(sys.argv[1]) / "crates/yu-core/src/recursive/branch/vm/select.rs"
text = src.read_text()
needle = "        I::Push(v) => Some(v),"
assert text.count(needle) == 1
text = text.replace(needle, r'''        I::Push(v) => {
            let code = image.bodies.at(image.public() + to).code;
            let (op, offset) = match code {
                [_, _, I::Op(op), _] => (format!("{op:?}"), if matches!(code[0], I::Capture(_)) {1} else {0}),
                [_, _] => ("atom".to_owned(), 0),
                _ => ("branch".to_owned(), 0),
            };
            let (kind, len) = match v {
                Value::Text(x) => ("text", x.len()),
                Value::Float(_) => ("float", 0),
                Value::Num(n) => ("int", n.to_string().len()),
                Value::Bit(_) => ("bit", 0),
                Value::Rat(_) => ("rat", 0),
            };
            eprintln!("lit {to} {position} {op} {offset} {kind} {len}");
            Some(v)
        }''')
src.write_text(text)
