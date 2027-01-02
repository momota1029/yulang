"""Check each taken guard and record the control frames it crosses."""
from pathlib import Path
from runpy import run_path
import sys

root = Path(sys.argv[1])
prior = Path(__file__).resolve().parent.parent / "2027-01-02-vm-fusion"
vm = root / "crates/yu-core/src/recursive/branch/vm.rs"
fused = "let mut jump = match *step" in vm.read_text()
if fused:
    vm.write_text(vm.read_text().replace("let mut jump = match *step", "let jump = match *step"))
run_path(str(prior / "probe.py"))
s = vm.read_text()
for part, at, count in [
    ("choices", "    pub fn jump(&mut self, target: usize)", "self.pending.len()"),
    ("handlers", "    pub fn empty(&self)", "self.frames.frames().count()")
]:
    file = vm.with_suffix("") / (part + ".rs")
    text = file.read_text()
    assert text.count(at) == 1
    file.write_text(text.replace(at, "    pub(super) fn trace_count(&self) -> usize { " + count + " }\n" + at))
for old, new in [
    ("let mut order = Vec::<u32>::new();",
     "let mut order = Vec::<u32>::new(); let mut edges = Vec::<[u32;6]>::new();"),
    ("for i in order {", """let mut flow = std::io::BufWriter::new(std::fs::File::create(path.with_extension("edges")).unwrap());
                            for edge in edges { for n in edge { flow.write_all(&n.to_le_bytes()).unwrap(); } }
                            for i in order {"""),
    ("std::fs::File::create(path).unwrap()", "std::fs::File::create(&path).unwrap()"),
    ("handlers.jump(target, steps)?;\n                    choices.jump(target);",
     """let guard = pc - 1;
                    let Step::Unless {test: register, target: expected} = steps[guard] else { panic!() };
                    assert_eq!(target, expected);
                    let h = handlers.trace_count();
                    let c = choices.trace_count();
                    handlers.jump(target, steps)?;
                    choices.jump(target);
                    assert!(matches!(machine.stack[register].atom().unwrap().value, Value::Bit(false)));
                    edges.push([order.len() as u32,guard as u32,h as u32,c as u32,
                        handlers.trace_count() as u32,choices.trace_count() as u32]);""")
]:
    assert s.count(old) == 1, old
    s = s.replace(old, new)
if fused:
    s = s.replace("let jump = match *step", "let mut jump = match *step")
    s = s.replace("assert!(end < 1 << 31);", "assert!(end < 1 << 30);")
    body = "observe(Some(to)," if ".guarded_bit(test)" in s else "jump = next"
    point = "pc += 1;\n                    " + body
    assert s.count(point) == 1
    s = s.replace(point, "hits[pc] += 1; order.push(pc as u32 | (1<<30)); " + point)

# The tape dumped at exit includes preparations made during execution.
# Record each attempt at its actual position, before the cold retry.
if fused:
    for old, new in [
        ("let mut edges = Vec::<[u32;6]>::new();", "let mut edges = Vec::<[u32;6]>::new(); let mut cold = Vec::<u32>::new();"),
        ("order.pop();", "order.pop(); cold.push(order.len() as u32);"),
        ("for i in order {", """let mut prep = std::io::BufWriter::new(std::fs::File::create(path.with_extension("prep")).unwrap());
                            for i in cold { prep.write_all(&i.to_le_bytes()).unwrap(); }
                            for i in order {""")
    ]:
        assert s.count(old) == 1
        s = s.replace(old, new)
vm.write_text(s)
