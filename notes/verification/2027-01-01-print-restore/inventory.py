"""Count the old writer's instructions in a disposable source copy."""
from pathlib import Path
import sys


def insert(path, marker, block):
    text = path.read_text()
    assert text.count(marker) == 1
    path.write_text(text.replace(marker, block + marker))


root = Path(sys.argv[1]) / "crates/yu-core/src"
insert(root / "recursive/branch/image/tape.rs", "        let mut writer = postcard::Serializer", """
        {
            use super::super::{Value, Instruction::*};
            let mut stats = std::collections::BTreeMap::new();
            for b in self.bodies.iter() {
                let key = match &b.code[..] {
                    [Capture(_), Return] => "read",
                    [Push(Value::Num(_)), Return] => "num",
                    [Push(Value::Text(_)), Return] => "text",
                    [Push(Value::Bit(_)), Return] => "bit",
                    [_, _, Op(_), Return] => "binary",
                    [_, JumpUnless(_), _, Jump(_), _, Return] => "select",
                    _ => "other",
                };
                let e = stats.entry(key).or_insert((0, 0));
                e.0 += 1;
                e.1 += b.code.len();
            }
            eprintln!("inventory {:?} bodies {}, public {} bytes {} {}", stats, self.bodies.len(),
                self.public(), size_of::<Body>(), size_of::<Instruction>());
        }
""")
insert(root / "effect/nominal/syntax/script/cache/print.rs", "        let mut out = Buffer(Vec::new());", """
        {
            let mut stats = std::collections::BTreeMap::new();
            for step in steps {
                let key = match step {
                    Step::Eval(_) => "eval",
                    Step::EvalRange { .. } => "range",
                    Step::Set { .. } => "set",
                    Step::List(_) => "list",
                    Step::Primitive(_) => "primitive",
                    Step::Handler(_) => "handler",
                    Step::Unless { .. } => "unless",
                    Step::Jump(_) => "jump",
                    _ => "other",
                };
                *stats.entry(key).or_insert(0) += 1;
            }
            eprintln!("inventory {:?} steps {} events {} bytes {} {} {}", stats, steps.len(),
                events.len(), size_of::<Step>(), size_of::<Event>(), size_of::<Action>());
        }
""")
