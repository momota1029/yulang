"""Count two-arm and multi-arm transfers after preparing the script."""
import sys
from pathlib import Path

vm=Path(sys.argv[1])/"crates/yu-core/src/recursive/branch/vm"


def patch(path, old, new):
    src = path.read_text()
    assert src.count(old) == 1, old
    path.write_text(src.replace(old, new))


p=vm/"select.rs"
with p.open("a") as f:
    f.write("""
thread_local! {
    static COUNT: std::cell::Cell<[usize; 6]> = Default::default();
}
pub(super) fn report() {
    COUNT.with(|v| eprintln!("counts {:?}", v.take()));
}
""")
mark="        match self {\n            Self::Pairs(run) => run.execute"
patch(p,mark,"""
        COUNT.with(|v| {
            let mut x = v.get();
            let (j,n) = match self {
                Self::Pairs(a) => (2*usize::from(a.lists), a.fields.len()),
                Self::Rows(a) => (4, a.width()),
            };
            x[j] += 1;
            x[j+1] += n;
            v.set(x);
        });
"""+mark)
mark = "                        return Some(Exit::Return(Outcome::Value(\n                            session.result(steps, machine.stack)?,"
patch(vm.with_suffix(".rs"), mark, "                        select::report();\n" + mark)
