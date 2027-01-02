"""Record prepared targets without altering the optimized CLI."""
from pathlib import Path
from runpy import run_path
import sys

guard = Path(__file__).resolve().parents[2] / "2027-01-02-vm-guard"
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
       ("Step::Chain(ref chain) => {", """Step::Chain(ref chain) => {
                        *order.last_mut()? |= 1 << 29;"""),
       ("=> chain.follow(", "=> chain.follow(&mut order, &mut hits, &mut edges,"))
update(root / "vm/select.rs",
       ('Step::Unless{test,target} => writeln!', '''Step::Chain(c) => {
                let a = c.assignment();
                let Source::Cell(yes) = a.sources[1] else { unreachable!() };
                writeln!(log, "Chain r{} r{} false r{} {}", a.to, a.test.unwrap(), yes, c.len())
            }
            Step::Unless{test,target} => writeln!'''))
update(root / "vm/select/chain.rs",
       ("    #[cfg(test)]\n    pub(super) fn replay", """    pub(super) fn len(&self) -> usize { 2 + usize::from(self.third.is_some()) }
    #[cfg(test)]
    pub(super) fn replay"""),
       ("        pc: &mut usize,", """        order: &mut Vec<u32>, hits: &mut [u64], edges: &mut Vec<[u32;6]>,
        pc: &mut usize,"""),
       ("            handlers.jump(target, steps)?;", """            let guard = *pc;
            let Step::Unless { test: r, target: expected } = steps[guard] else { unreachable!() };
            assert_eq!(target,expected);
            let h=handlers.trace_count();
            let c=choices.trace_count();
            handlers.jump(target, steps)?;"""),
       ("            choices.jump(target);", """            choices.jump(target);
            assert!(matches!(cells[r].atom()?.value,Value::Bit(false)));
            edges.push([order.len() as u32,guard as u32,h as u32,c as u32,
                handlers.trace_count() as u32, choices.trace_count() as u32]);"""),
       ("            let to = link.to as usize;", """            hits[target]+=1;
            order.push(target as u32 | (1<<30));
            let to = link.to as usize;"""))
