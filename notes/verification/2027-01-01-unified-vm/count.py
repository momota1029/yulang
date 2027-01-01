"""Measure source entries and deliveries, in a disposable tree only."""
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
program = root / "crates/yu-core/src/effect/nominal/syntax/script/cps/program"
source = program / "machine/ssa/execute.rs"
text = source.read_text()
body = program.with_suffix(".rs").read_text().split("enum Instr {", 1)[1].split("\n}", 1)[0]
arms = []
for name, kind in re.findall(r"^    ([A-Z]\w+) *(.)", body, re.M):
    suffix = {"(": "(..)", "{": "{..}", ",": ""}[kind]
    arms.append(f'Instr::{name}{suffix} => "{name}",')


def insert(mark, code):
    global text
    assert text.count(mark) == 1, mark
    text = text.replace(mark, mark + "\n" + code)


insert('        let graph = &self.p.graph.0;', '''
        #[derive(Default)]
        struct Counts(std::collections::BTreeMap<&'static str,u64>);
        impl Drop for Counts {
            fn drop(&mut self) {
                for (key, count) in &self.0 { eprintln!("vm-count {key} {count}"); }
            }
        }
        let mut freq = Counts::default();
        eprintln!("vm-count +source_bytes {}", std::mem::size_of::<Instr>());
        eprintln!("vm-count +block_bytes {}", std::mem::size_of::<Block>());
        eprintln!("vm-count +blocks {}", graph.len());
''')
fetch = '            let block = graph.get(self.pc).ok_or(Invalid)?;'
if fetch not in text:
    fetch = fetch.replace('= graph.', '= *graph.')
insert(fetch,
       '            *freq.0.entry(match self.p.code[self.pc] {' +
       '\n'.join(arms) + '}).or_default() += 1;')
insert('                Next::Branch(miss) => {', 'eprintln!("vm-count +branch 1");')
text = text.replace('Next::Jump(pc) => self.pc = pc as usize,',
                    'Next::Jump(pc) => { eprintln!("vm-count +jump 1"); self.pc = pc as usize },')
text = text.replace('Next::Exit(exit) => return self.exit_with(exit, value),', '''
    Next::Exit(exit) => {
        eprintln!("vm-count +{exit:?} 1");
        return self.exit_with(exit, value)
    },''')
source.write_text(text)
