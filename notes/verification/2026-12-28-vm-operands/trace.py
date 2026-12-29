"""Count operations only on a fresh disposable copy of the unmodified tree."""
from pathlib import Path

core = Path("crates/yu-core")
vm = core / "src/recursive/branch/vm.rs"
handlers = vm.with_suffix("") / "handlers.rs"


def insert(path, at, body):
    src = path.read_text()
    assert src.count(at) == 1, at
    path.write_text(src.replace(at, at + body))


with (core / "src/lib.rs").open("a") as f:
    f.write("""
pub static TRACE: [std::sync::atomic::AtomicUsize; 80] =
    [const { std::sync::atomic::AtomicUsize::new(0) }; 80];
pub(crate) fn count_trace(i: usize) {
    TRACE[i].fetch_add(1, std::sync::atomic::Ordering::Relaxed);
}
""")
insert(vm, "fn copy_scalar(&mut self, value: &Value) {", """
        let kind = |v: &Value| match v {
            Value::Num(_) => 0usize, Value::Bit(_) => 1, Value::Text(_) => 2,
            Value::Rat(_) => 3, Value::Float(_) => 4,
        };
        let old = self.atom().filter(|a| a.tag.is_none()).map(|a| &a.value);
        crate::count_trace(6 * old.map_or(5, kind) + kind(value));
        if old.is_some_and(|v| v == value) {crate::count_trace(36 + kind(value));}
        if let (Some(Value::Text(x)), Value::Text(y)) = (old, value)
            && std::sync::Arc::ptr_eq(x, y) {crate::count_trace(41);}""")
insert(core / "src/effect/stack.rs", "impl<T> Stack<T> {", """
    pub(crate) fn trace_fresh(&self) -> bool { !self.fresh.is_empty() }""")
insert(handlers, "pub fn jump(&mut self, to: usize, steps: &[Step]) -> Option<()> {", """
        crate::count_trace(if self.empty() {42} else if self.frames.trace_fresh() {43} else {44});""")
insert(handlers, "if id < to && to < table(steps, id)?.after {\n                return Some(());\n            }", """
            crate::count_trace(45);""")
insert(vm, "machine.stack = session.registers(slots);", """
        eprintln!("sizes slot={} value={} step={} slots={} words={}", size_of::<Slot>(),
            size_of::<Value>(), size_of::<Step>(), slots, steps.len());""")
insert(vm, "Step::Eval(_) | Step::Sum(_) | Step::EvalRange { .. } => {", """
                    crate::count_trace(if matches!(step,Step::Eval(_)) {46} else {47});""")
insert(vm, "let x = if let Some(result) = machine.direct(body, bias) {", """
                            if let [a, b, I::Op(op), I::Return] = body.code.as_slice() {
                                use super::Op; let i = match op { Op::Append => 0, Op::Real(_) => 1, Op::Rational(_) => 2,
                                   Op::Add | Op::Sub | Op::Mul | Op::Div => 3, _=>4 };
                                let k = usize::from(matches!(a,I::Push(_))) + 2 * usize::from(matches!(b,I::Push(_)));
                                crate::count_trace(48 + 4*i + k);
                                crate::count_trace(if matches!(step,Step::Eval(_)) {68} else {69});
                            } else {crate::count_trace(70);}""")
insert(vm, "Step::Assign(ref assignment) => {", """
                    crate::count_trace(71);""")
insert(vm, "Step::Select(ref run) => {", """
                    crate::count_trace(72);""")
insert(vm, "Step::Set { to, from } => {\n                    let x = machine.stack.get(from)?;", """
                    crate::count_trace(73);""")
insert(vm.with_suffix("") / "choices.rs", "pub fn jump(&mut self, target: usize) {", """
        crate::count_trace(if self.pending.is_empty() {74} else {75});""")
p = core / "examples/math_pdf/main.rs"
s = p.read_text()
assert s.count(".spawn(run)") == 1
p.write_text(s.replace(".spawn(run)", """.spawn(|| {
            let res = run();
            eprintln!("trace {:?}", yu_core::TRACE);
            res
        })"""))
