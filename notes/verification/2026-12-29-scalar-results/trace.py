"""Apply to a fresh, disposable control build. Count dynamic operand kinds and writes."""
from pathlib import Path

b = Path("crates/yu-core/src/recursive/branch")
p = b / "vm.rs"
s = p.read_text()


def patch(source, key, more):
    assert source.count(key) == 1
    return source.replace(key, key + more)


s = patch(s, "machine.stack = session.registers(slots);", """
        let _writes = Writes;
""")
s = patch(s, "publish(Some(i), &x)?;", """
                                result_kind(0, &machine.stack[i], &x);
""")
s = patch(s, "publish(Some(i), &x.atom()?.value)?;", """
                        result_kind(25, &machine.stack[i], &x.atom()?.value);
""")
s += """
#[cfg(feature="syntax")]
struct Writes;

static COUNTERS: [std::sync::atomic::AtomicU64; 100] =
    [const { std::sync::atomic::AtomicU64::new(0) }; 100];

fn kind(v: &Value) -> usize {
    match v {
        Value::Bit(_) => 0,
        Value::Float(_) => 1,
        Value::Num(_) => 2,
        Value::Rat(_) => 3,
        Value::Text(_) => 4,
    }
}
fn count(i: usize) {
    COUNTERS[i].fetch_add(1, std::sync::atomic::Ordering::Relaxed);
}
fn result_kind(base: usize, slot: &Slot, v: &Value) {
    if let Some(a) = slot.atom().filter(|a| a.tag.is_none()) {
        count(base + 5 * kind(&a.value) + kind(v));
    }
}
#[cfg(feature="syntax")]
impl Drop for Writes {
    fn drop(&mut self) {
        for (i,c) in COUNTERS.iter().enumerate() {
            let n = c.swap(0, std::sync::atomic::Ordering::Relaxed);
            if n > 0 {
                eprintln!("WRITES {} {} {} {n}", ["binary", "initializer", "real", "other"][i/25], i % 25 / 5, i % 5);
            }
        }
    }
}
"""
p.write_text(s)
p = b / "vm/select.rs"
s = patch(p.read_text(), "let right = self.inputs[1].scalar(image, inputs)?;", """
        super::count((if matches!(self.op, Op::Real(_)) { 50 } else { 75 }) +
                     5 * super::kind(left) + super::kind(right));
""")
p.write_text(s)
