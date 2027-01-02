"""Record PC order and decoded operands using the prior probe on an isolated tree."""
from pathlib import Path
from runpy import run_path
import sys

root = Path(sys.argv[1])
run_path(str(Path(__file__).resolve().parent.parent / "2027-01-02-vm-scalar-dispatch/probe.py"))
select = root / "crates/yu-core/src/recursive/branch/vm/select.rs"
s = select.read_text()
start = s.index('            Step::Binary(b) => writeln!(log')
stop = s.index('            Step::Unless{test,target}', start)
select.write_text(s[:start] + r'''            Step::Binary(b) => {
                let (l, r) = match b.inputs {
                    Inputs::Pair([x,y]) => (source(x, b.to),source(y, b.to)),
                    Inputs::Integer {cell, literal, literal_first} => {
                        let pair = (format!("r{cell}"), format!("n{literal}"));
                        if literal_first { (pair.1,pair.0) } else { pair }
                    }
                    Inputs::TextEq {left,..} => (format!("r{left}"), "text".into()),
                };
                writeln!(log,"Binary r{} {:?} {l} {r}",b.to,b.op)
            }
            Step::Offer{..} => writeln!(log,"Offer"),
            Step::Resolve{..} => writeln!(log,"Resolve"),
            Step::Defer(_) => writeln!(log,"Defer"),
''' + s[stop:])

# The upper bit marks a local successor. Do not count cold retries.
vm = root / "crates/yu-core/src/recursive/branch/vm.rs"
s = vm.read_text()
if "let mut op = first_op;" in s:
    for needle, replacement in [
        ("let mut order = Vec::<u32>::new();",
         "assert!(end < 1 << 31); let mut order = Vec::<u32>::new();"),
        ("op = next;\n                        pc += 1;",
         "op = next; hits[pc] += 1; order.push(pc as u32 | (1<<31)); pc += 1;"),
        ("pc -= 1;\n                    while let Some(&Step::Set",
         "pc -= 1; let start_of_run = pc; while let Some(&Step::Set"),
        ("let x = machine.stack.get(from)?;",
         "if pc != start_of_run { hits[pc] += 1; order.push(pc as u32 | (1<<31)); } let x = machine.stack.get(from)?;"),
    ]:
        assert s.count(needle) == 1, needle
        s = s.replace(needle, replacement)
    vm.write_text(s)
