"""Record prepared targets without altering the optimized CLI."""
from pathlib import Path
from runpy import run_path
import sys

guard = Path(__file__).resolve().parents[1] / "2027-01-02-vm-guard"
run_path(str(guard / "probe.py"))
root = Path(sys.argv[1]) / "crates/yu-core/src/recursive/branch"
vm = root / "vm.rs"
if "Step::Chain(ref chain)" not in vm.read_text():
    sys.exit(0)


def update(path, *pairs):
    s = path.read_text()
    for old, new in pairs:
        assert s.count(old) == 1, (old, s.count(old))
        s = s.replace(old, new)
    path.write_text(s)


update(vm, ("assert!(end < 1 << 31);", "assert!(end < 1 << 29);"),
       ("pc = chain.execute(", """*order.last_mut()? |= 1 << 29;
                    pc = chain.execute(&mut order, &mut hits, &mut edges,"""))
update(root / "vm/select.rs",
       ('Step::Unless{test,target} => writeln!', '''Step::Chain(c) => writeln!(log, "Chain r{} {} {}", c.test, c.target(), c.len()),
            Step::Unless{test,target} => writeln!'''))
update(root / "vm/select/chain.rs",
       ("    test: u32,", "    pub(super) test: u32,"),
       ("    #[cfg(test)]\n    pub(crate) fn target", """    pub(super) fn len(&self) -> usize { 2 + usize::from(self.third.is_some()) }
    pub(crate) fn target"""),
       ("        mut pc: usize,", """        order: &mut Vec<u32>, hits: &mut [u64], edges: &mut Vec<[u32;6]>,
        mut pc: usize,"""),
       ("            handlers.jump(target, steps)?;", """            let guard = if pc == initial { pc - 1 } else { pc };
            let (r, t) = match &steps[guard] {
                Step::Unless {test,target} => (*test,*target),
                Step::Chain(c) => (c.test as usize,c.target()),
                _ => unreachable!(),
            };
            assert_eq!(target,t);
            let h=handlers.trace_count();
            let c=choices.trace_count();
            handlers.jump(target, steps)?;"""),
       ("        for link in [self.first", """        let initial = pc;
        for link in [self.first"""),
       ("            choices.jump(target);", """            choices.jump(target);
            assert!(matches!(cells[r].atom()?.value,Value::Bit(false)));
            edges.push([order.len() as u32,guard as u32,h as u32,c as u32,
                handlers.trace_count() as u32, choices.trace_count() as u32]);"""),
       ("            let to = link.to as usize;", """            hits[target]+=1;
            order.push(target as u32 | (1<<30));
            let to = link.to as usize;"""))
