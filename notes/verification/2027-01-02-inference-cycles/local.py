"""Place the old and new loops in one throwaway check_at build."""
from pathlib import Path
import shutil
import sys

base = Path(sys.argv[1])
src = base / "src/crates/yu-core/src"
path = src / "effect/nominal/syntax/script/rows/shape.rs"
old = path.read_text()
new = Path(sys.argv[2]).read_text()
entry = "pub(super) fn acyclic(&self) -> Option<()> {"
mark = "                marks[i] = Mark::Active;\n"
branch = "                    if marks[child] == Mark::Active {"
start = "                let pending = |child: Id| {"


def body(s):
    i = s.index(entry)
    return s[i:s.index("\n    }", i)+6]


def move_mark(s, later):
    target = branch if later else start
    line = mark if later else "    " + mark
    assert s.count(line) == s.count(target) == 1
    return s.replace(line, "").replace(target, ("    " if later else "") + mark + target)


a, b = body(old), body(new)
wrapper = entry + """
    crate::cycle_meter::compare(self, [
        Self::original, Self::drain, Self::delay, Self::both,
    ])
}
"""
for label, code in [("original", a), ("drain", move_mark(b, False)),
                    ("delay", move_mark(a, True)), ("both", b)]:
    wrapper += "\n#[inline(never)]\n" + code.replace("pub(super) fn acyclic", "fn " + label) + "\n"
path.write_text(old.replace(a, wrapper))
shutil.copyfile(Path(__file__).with_name("local.rs"), src / "cycle_meter.rs")
with (src / "lib.rs").open("a") as lib:
    lib.write("\npub mod cycle_meter;\n")

probe = (base / "bench/probe.rs").read_text()
probe = probe.replace('if mode == "--check" {', '''if mode == "--check" {
    eprintln!("file,sample,calls,repeats,original,drain,delay,both");''')
probe = probe.replace("let checked = lib", "yu_core::cycle_meter::reset(); let checked = lib")
probe = probe.replace('println!("{file:?} {checked:?}");', '''
    println!("{file:?} {checked:?}");
    yu_core::cycle_meter::dump(file.file_name().unwrap().to_str().unwrap());''')
(base / "probe/probe.rs").write_text(probe)
