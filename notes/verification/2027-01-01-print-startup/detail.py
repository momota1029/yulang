"""Extra markers after running print-wall/split.py and print-work/instrument.py on a temporary copy."""
from pathlib import Path
import sys
base = Path(sys.argv[1]) / "crates/yu-core/src/effect/nominal/syntax"
def edit(path, patches):
    text = (base / path).read_text()
    for old, new in patches:
        assert text.count(old)==1, old
        text = text.replace(old, new)
    (base / path).write_text(text)

edit("script.rs", [
    ("if let Some(output) = save {", 'if let Some(output) = save {\n            mark_end("build_image");'),
    ("BodyWork::report();", '''eprintln!("count steps {} events {}", d.steps.len(), d.publish.len());
        if std::env::var_os("TRACE_BODIES").is_some() {BodyWork::report();}'''),
])
timer = """
        let mut start = std::time::Instant::now();
        let mut lap = |name:&str| {
            eprintln!("stage_ns {} {}", name,start.elapsed().as_nanos());
            start = std::time::Instant::now();
        };
"""
edit("script/cache/print.rs", [
    ("let bytes = self.slot.read()?;", timer + "let bytes = self.slot.read()?;"),
    ("let code = tape::decode(code)?;", 'lap("manifest"); let code = tape::decode(code)?; lap("inflate");'),
    ("let program = Program::from_print_image", 'lap("schedule"); let program = Program::from_print_image'),
    ("drop(code);", 'lap("image"); drop(code);'),
    ("let mut script = Script::new", 'lap("steps"); let mut script = Script::new'),
    ("Some(Checked { script, strings })", 'lap("bindings"); Some(Checked { script, strings })'),
])
