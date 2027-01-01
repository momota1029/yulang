"""Patch a disposable checkout for counts only, separate from timing."""
from pathlib import Path
import sys

src = Path(sys.argv[1]) / "crates/yu-core/src"


def before(path, mark, code):
    text = path.read_text()
    assert text.count(mark) == 1, mark
    path.write_text(text.replace(mark, code + "\n" + mark))


vm = src / "recursive/branch/vm.rs"
script = src / "effect/nominal/syntax/script.rs"
# On the optimized version only measure remaining observer calls.
if "--emissions" not in sys.argv:
    before(vm, "let (mut pc, steps) = session.start(steps, &mut machine.stack)?;", """
            let mut freq = [0usize; 10];
            let mut prev = 2;
            let mut adj = [[0usize; 10]; 2];
            let mut binary_ok = 0;
""")
    before(vm, "                    return Some(Exit::Return(Outcome::Value(\n                        session.result(steps, machine.stack)?,", """
                        eprintln!("steps assign binary eval range select set unless jump list other {freq:?}");
                        eprintln!("after_assign {:?} after_binary {:?} binary_ok {binary_ok}", adj[0], adj[1]);
""")
    before(vm, "            pc += 1;\n            match *step {", """
                let id = match step {
                    Step::Assign(_) => 0, Step::Binary(_) => 1, Step::Eval(_) => 2,
                    Step::EvalRange { .. } => 3, Step::Select(_) => 4, Step::Set { .. } => 5,
                    Step::Unless { .. } => 6, Step::Jump(_) => 7, Step::List(_) => 8,
                    _ => 9,
                };
                if prev < 2 { adj[prev][id] += 1; }
                freq[id] += 1;
                prev = id;
""")
    before(vm, "                                publish(Some(i), &x)?;", "binary_ok += 1;")
before(script, "let mut emit = |index: Option<usize>, value: &Value| {", "let mut counts = [0usize; 3];")
before(script, "            match event {\n                Emission::Pending => return None,", """
            counts[match event { Emission::Local => 0, Emission::Opaque => 1, _ => 2 }] += 1;
""")
before(script, "        if let Some(e) = terminal_failure {", 'eprintln!("notifications local opaque other {counts:?}");')
