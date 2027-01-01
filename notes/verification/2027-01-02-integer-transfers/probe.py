"""Count integer transfers in an isolated source tree. Not part of the timed binary."""
import sys
from pathlib import Path

vm = Path(sys.argv[1]) / "crates/yu-core/src/recursive/branch/vm"


def replace(path, old, new):
    src = path.read_text()
    assert src.count(old) == 1, old
    path.write_text(src.replace(old, new))


site = 0
for name, sites in [
    ("select.rs", ["out[0].copy_scalar(", "choices.destination(cells, to)?.copy_scalar(",
                   "dst.copy_scalar("]),
    ("choices.rs", ["to.copy_scalar("]),
    ("lists.rs", ["after[0].copy_scalar("]),
]:
    for mark in sites:
        if site == 2 and "if self.contiguous[b]" in (vm/name).read_text():
            count = "dst.copy_scalar(&atom.value);"
            replace(vm/name, count, "dst.copy_scalar(2, &atom.value);")
        if site == 2:
            replace(vm/name, mark+"pair", mark+"2, pair")
        else:
            replace(vm/name, mark, mark + str(site) + ", ")
        site += 1

path = vm.with_suffix(".rs")
replace(path, "impl Slot {", """
thread_local! {
    static INTS: std::cell::RefCell<[[[u64; 6]; 4]; 5]> =
        const { std::cell::RefCell::new([[[0; 6]; 4]; 5]) };
}
fn integer_report() {
    INTS.with_borrow_mut(|counts| {
        for (name, rows) in ["cell", "literal", "batch", "transfer", "item"].into_iter().zip(*counts) {
            for (size, row) in ["zero", "1..32", "33..64", "65+"].into_iter().zip(rows) {
                if row[0] > 0 { eprintln!("{name} {size} {row:?}"); }
            }
        }
        *counts = Default::default();
    });
}
impl Slot {""")
replace(path, "fn copy_scalar(&mut self, value: &Value) {", """
    fn copy_scalar(&mut self, site: usize, value: &Value) {
        if let Value::Num(n) = value {
            INTS.with_borrow_mut(|counts| {
                let size = match n.bits() { 0 => 0, 1..=32 => 1, 33..=64 => 2, _ => 3 };
                let row = &mut counts[site][size];
                row[0]+=1;
                if let Self::Atom(Atom { tag: None, value: Value::Num(old) }) = self {
                    row[1]+=1;
                    row[2]+=u64::from(old == n);
                    row[3]+=u64::from(old.bits() == 0);
                    row[4]+=u64::from(old.bits() > 64);
                    row[5]+=u64::from(old.sign() != n.sign());
                }
            });
        }
""")
mark = "                        return Some(Exit::Return(Outcome::Value(\n                            session.result(steps, machine.stack)?,"
replace(path, mark, "                        integer_report();\n" + mark)

# Additional census of the shape of the selected and unselected arms.
select = vm/"select.rs"
replace(select, "impl Selection {", """
thread_local! {
    static ARMS: std::cell::RefCell<[[u64; 12]; 2]> = Default::default();
}
pub(super) fn arms_report() {
    ARMS.with_borrow_mut(|rows| {
        for (name, counts) in ["scalar", "list"].into_iter().zip(*rows) {
            if counts[0] > 0 { eprintln!("groups {name} {counts:?}"); }
        }
        *rows = Default::default();
    });
}
impl Selection {""")
mark = "        let end = self.first + self.fields.len();"
replace(select, mark, mark + """
        ARMS.with_borrow_mut(|rows| {
            let row = &mut rows[self.lists as usize];
            let width = self.fields.len() as u64;
            let prefix = |src| matches!(src, Source::Cell(i) if (i as usize)<self.first);
            row[8] += self.fields.windows(2).filter(|two| matches!(
                (two[0][b],two[1][b]),(Source::Cell(i),Source::Cell(j)) if i.checked_add(1)==Some(j)
            )).count() as u64;
            if let Source::Cell(start) = self.fields[0][b] {
                if start as usize + self.fields.len() <= self.first &&
                    self.fields.iter().enumerate().all(|(j,p)| p[b]==Source::Cell(start+j as u32)) {
                    row[9]+=width;
                }
                if self.fields.iter().all(|p| p[b]==Source::Cell(start)) { row[10]+=width; }
            }
            if self.fields.iter().all(|p| matches!(p[b],Source::Cell(_))) { row[11]+=width; }
            row[0]+=1;
            row[1]+=width;
            row[2]+=self.fields.iter().filter(|p| prefix(p[b])).count() as u64;
            row[3]+=self.fields.iter().filter(|p| matches!(p[b], Source::Literal(_))).count() as u64;
            row[4]+=self.fields.iter().filter(|p| matches!(p[b], Source::Bit(_))).count() as u64;
            if self.fields.iter().all(|p| prefix(p[b])) { row[5]+=width; }
            if self.fields.iter().flatten().all(|s| prefix(*s)) { row[6]+=width; }
            if self.fields.iter().flatten().all(|s| matches!(s,Source::Cell(_))) { row[7]+=width; }
        });
""")
replace(path, "fn integer_report() {", "fn integer_report() {\n    select::arms_report();")

if "if y.is_zero()" in path.read_text():
    replace(path, "fn integer_report() {", """
thread_local! { static CLONES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) }; }
fn integer_report() {
    CLONES.with(|n| eprintln!("integer_clones {}",n.replace(0)));""")
    replace(path, "    to.clone_from(from);", """
    CLONES.with(|n| n.set(n.get()+1));
    to.clone_from(from);""")
