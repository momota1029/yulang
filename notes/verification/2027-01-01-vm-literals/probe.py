"""Instrument an isolated source copy. No counts in the timed builds."""
from pathlib import Path
import sys

vm = Path(sys.argv[1]) / "crates/yu-core/src/recursive/branch/vm"


def patch(path, old, new):
    s = path.read_text()
    assert s.count(old) == 1, old
    path.write_text(s.replace(old, new))


p = vm / "select.rs"
mark = "#[inline(never)]\nfn literal("
patch(p, mark, """
thread_local! {
    static TRACE: std::cell::RefCell<Vec<(usize,usize,&'static str)>> = Default::default();
}
pub(super) fn report(n: usize) {
    TRACE.with_borrow_mut(|reads| {
        use std::io::Write;
        let mut out = std::io::BufWriter::new(std::io::stderr().lock());
        writeln!(out,"start {n}").unwrap();
        for (slot, index, kind) in reads.drain(..) {
            writeln!(out,"{slot} {index} {kind}").unwrap();
        }
    });
}
""" + mark)
patch(p, "I::Push(v) => Some(v),", """I::Push(v) => {
            let name = match v {
                Value::Text(s) if s.is_empty() => "empty",
                Value::Text(_) => "text",
                Value::Num(n) => match i32::try_from(n) {
                    Ok(0) => "zero", Ok(1) => "one", Ok(-1) => "minus",
                    Ok(_) => "other", Err(_) => "big",
                },
                Value::Bit(_) => "bit",
                Value::Rat(_) => "rat",
                Value::Float(_) => "real",
            };
            TRACE.with_borrow_mut(|reads| reads.push((to, offset, name)));
            Some(v)
        },""")
p = vm.with_suffix(".rs")
mark = "                    return Some(Exit::Return(Outcome::Value(\n                        session.result(steps, machine.stack)?,"
patch(p, mark, "                    select::report(slots);\n" + mark)
