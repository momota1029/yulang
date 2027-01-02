"""Add site and transfer counts in a separate tree, outside the timed binaries."""
from pathlib import Path
import sys
from subprocess import run

here = Path(__file__).resolve().parent
root = Path(sys.argv[1])
run([sys.executable, "-B", here.parent / "2027-01-02-selection-reads/probe.py", root], check=True)
base = root / "crates/yu-core/src"
vm = base / "recursive/branch/vm"
script = base / "effect/nominal/syntax/script"


def edit(path, old, new):
    s = path.read_text()
    assert s.count(old) == 1, old
    path.write_text(s.replace(old, new))


for name, statement, node in [
    ("control.rs", "value = self.merge(test, yes, value, n)?;", "n"),
    ("control.rs", "value = self.merge(test, yes, value, site)?;", "site"),
    ("patterns.rs", "result = self.merge(test, value, result, block)?;", "block"),
    ("effects/escape.rs", "result = self.merge(test, value, result, site)?;", "site"),
]:
    edit(script/name, statement, f'''let trace_start = self.cells.len();
        {statement}
        if self.cells.len()-trace_start>=4 {{
            eprintln!("span {{trace_start}} {{}} {{}}", self.cells.len()-trace_start, u32::from({node}.text_range().start()));
        }}''')
p = script / "control/product_join.rs"
edit(p, "        if (2..=64).contains(&count)", """        let trace_start = self.cells.len();
        if (2..=64).contains(&count)""")
edit(p, "            return Ok(result);", """
            eprintln!("span {trace_start} {} {}", self.cells.len()-trace_start, u32::from(site.text_range().start()));
            return Ok(result);""")
p = vm.with_suffix(".rs")
edit(p, "    fn copy_scalar(&mut self, value: &Value) {", """
    #[track_caller]
    fn copy_scalar(&mut self, value: &Value) {
        let caller = std::panic::Location::caller();
        let kind = match value {
            Value::Num(_) => 0, Value::Bit(_) => 1, Value::Text(_) => 2,
            Value::Float(_) => 3, Value::Rat(_) => 4,
        };
        let equal = matches!(self, Slot::Atom(a) if a.tag.is_none() && a.value == *value);
        MOVES.with_borrow_mut(|m| {
            let key = (caller.file().rsplit('/').next().unwrap(), caller.line(), crate::recursive::branch::vm::SITE.get(), kind);
            let row = m.entry(key).or_default();
            row.0 += 1;
            row.1 += usize::from(equal);
        });
""")
edit(p, "                    choices.transfer(&mut machine.stack, from, to)?;",
     "                    SITE.set(pc-1);\n                    choices.transfer(&mut machine.stack, from, to)?;")
edit(p, "        ACCESSES.with_borrow_mut(|(past, events)| {\n            use std::collections::BTreeMap;", """
        MOVES.with_borrow_mut(|m|{
            for ((file,line,pc,kind),(count,equal)) in std::mem::take(m) {
                eprintln!("move {file} {line} {pc} {kind} {count} {equal}");
            }
        });
        ACCESSES.with_borrow_mut(|(past, events)| {
            use std::collections::BTreeMap;""")
with p.open('a') as f:
    f.write("""
thread_local! {
    static MOVES: std::cell::RefCell<std::collections::BTreeMap<(&'static str,u32,usize,usize),(usize,usize)>> = Default::default();
}
""")
for path, marker, code in [
    ("select.rs", "let cells = choices.write_prefix(cells, self.first..end)?;", """
        if !self.lists {
            let same = self.fields.iter().filter(|p| p[0]==p[1]).count();
            eprintln!("arms {} {} {} {} {}", crate::recursive::branch::vm::SITE.get(), self.first, self.fields.len(), b, same);
        }"""),
    ("select/rows.rs", "let cells = choices.write_prefix(cells, self.first..end)?;", """
        let same = (0..self.width).filter(|&i| self.values.chunks_exact(self.width)
            .all(|r| r[i]==self.values[i])).count();
        eprintln!("arms {} {} {} {} {}", crate::recursive::branch::vm::SITE.get(), self.first, self.width, row, same);"""),
]:
    edit(vm/path, marker, marker+code)
