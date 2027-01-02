"""Inspect executed literal loads in a disposable build, without logging strings."""
from pathlib import Path
import sys

src = Path(sys.argv[1]) / "crates/yu-core/src/recursive/branch/vm/select.rs"
text = src.read_text()
needle = "        I::Push(v) => Some(v),"
assert text.count(needle) == 1
src.write_text(text.replace(needle, r'''        I::Push(v) => {
            let index = image.public() + to;
            let code = image.bodies.at(index).code;
            let (op, side) = match code {
                [a, b, I::Op(op), _] => {
                    let side = match (a,b) {
                        (I::Capture(_), I::Push(_)) => "right",
                        (I::Push(_), I::Capture(_)) => "left",
                        _ => "both",
                    };
                    (format!("{op:?}"), side)
                },
                [_, _] => ("atom".into(), "-"),
                [_, _, _, _, _, _] => ("branch".into(), "-"),
                _ => ("rows".into(), "-"),
            };
            if let Value::Num(n) = v {
                eprintln!("num {to} {position} {op} {side} {n}");
            } else {
                eprintln!("other");
            }
            Some(v)
        }'''))
