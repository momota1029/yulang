"""Apply counters to a disposable checkout only."""
from pathlib import Path
import sys

vm = Path(sys.argv[1]) / "crates/yu-core/src/recursive/branch/vm.rs"


def patch(old, new):
    text = vm.read_text()
    assert text.count(old) == 1, old
    vm.write_text(text.replace(old, new))


patch("impl Slot {", """
thread_local! {
    static WRITES: std::cell::RefCell<[[[usize; 3]; 5]; 7]> = const {
        std::cell::RefCell::new([[[0; 3]; 5]; 7])
    };
}
fn count_write(site: usize, old: &Slot, v: &Value) {
    let kind = |v: &Value| match v {
        Value::Bit(_) => 0, Value::Num(_) => 1, Value::Text(_) => 2,
        Value::Float(_) => 3, Value::Rat(_) => 4,
    };
    let prev = old.atom().filter(|a| a.tag.is_none()).map(|a| &a.value);
    let same = prev.is_some_and(|p| match (p,v) {
        (Value::Text(x),Value::Text(y)) => std::sync::Arc::ptr_eq(x,y),
        (Value::Float(x),Value::Float(y)) => x==y,
        _ => p==v,
    });
    WRITES.with_borrow_mut(|all| {
        let row = &mut all[site][kind(v)];
        row[0]+=1;
        row[1]+=usize::from(prev.map(kind)==Some(kind(v)));
        row[2]+=usize::from(same);
    });
}
fn report_writes() {
    WRITES.with_borrow_mut(|all| {
        for (name, row) in ["copy", "assignment", "binary", "assignment_guard", "binary_guard",
                             "assignment_next", "binary_next"].into_iter().zip(all.iter()) {
            eprintln!("{name} {row:?}");
        }
        *all = Default::default();
    });
}
impl Slot {""")
mark = "fn copy_scalar(&mut self, value: &Value) {"
patch(mark, mark + "\n        count_write(0, self, value);")
mark = "                        return Some(Exit::Return(Outcome::Value(\n                            session.result(steps, machine.stack)?,"
patch(mark, "                        report_writes();\n" + mark)
select = vm.with_suffix("") / "select.rs"
with select.open("a") as f:
    f.write("""
impl Assignment {
    pub(super) fn inspect(&self, image: &Image, cells: &[Slot], next: Option<&Step>) {
        let i = self.to as usize;
        let v = self.sources[arm(self.test,cells).unwrap()]
            .scalar(image, &cells[..i]).unwrap();
        super::count_write(1,&cells[i],v);
        if matches!(next, Some(Step::Unless{test,..}) if *test==i) {
            super::count_write(3,&cells[i],v);
        }
        if matches!(next, Some(Step::Assign(_) | Step::Binary(_))) {
            super::count_write(5,&cells[i],v);
        }
    }
}
""")
mark = "                    Step::Assign(ref assignment) =>"
if "let jump = match *step {" in vm.read_text():
    anchor = "                let jump = match *step {"
    patch(anchor, """
                if let Step::Assign(ref a) = *step {
                    a.inspect(&exe.0, &machine.stack, steps.get(pc));
                }
""" + anchor)
    source = select.read_text()
    anchor = "            return (!bit).then_some(*target);"
    assert source.count(anchor) == 1
    select.write_text(source.replace(anchor, """
            super::FORWARDED.with(|n| n.set(n.get() + 1));
""" + anchor))
    patch("fn report_writes() {", """
thread_local! { static FORWARDED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) }; }
fn report_writes() {
    FORWARDED.with(|n| eprintln!("forwarded {}",n.replace(0)));""")
else:
    mark += " {"
    patch(mark, mark + "\n                        assignment.inspect(&exe.0, &machine.stack, steps.get(pc));")
mark = "                        observe(Some(i), &v)?;"
patch(mark, """
                        count_write(2, &machine.stack[i], &v);
                        if matches!(steps.get(pc),Some(Step::Unless{test,..}) if *test==i) {
                            count_write(4, &machine.stack[i], &v);
                        }
                        if matches!(steps.get(pc),Some(Step::Assign(_) | Step::Binary(_))) {
                            count_write(6, &machine.stack[i], &v);
                        }
""" + mark)
