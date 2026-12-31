"""Apply only in a scratch archive. Print dispatch counts outside the timed runs."""
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
p = root / "crates/yu-core/src/effect/nominal/syntax/script/cps/program"
source = p / "machine.rs"
body = p.with_suffix(".rs").read_text().split("enum Instr {", 1)[1].split("\n}", 1)[0]
arms = []
for name, kind in re.findall(r"^    ([A-Z]\w+) *(.)", body, re.M):
    suffix = {"(": "(..)", "{": "{..}", ",": ""}[kind]
    arms.append(f'{name}{suffix} => "{name}",')

text = source.read_text()
def insert(mark, code):
    global text
    assert text.count(mark) == 1, mark
    text = text.replace(mark, mark + "\n" + code)

insert('        use Instr::*;', '''
        #[derive(Default)]
        struct Counts(std::collections::BTreeMap<&'static str,u64>);
        impl Counts {
            fn hit(&mut self, key: &'static str) { *self.0.entry(key).or_default()+=1; }
        }
        impl Drop for Counts {
            fn drop(&mut self) {
                for (key, count) in &self.0 { eprintln!("vm-count {key} {count}"); }
            }
        }
        let mut freq = Counts::default();''')
insert('            let op = self.p.code[self.pc];', '            freq.hit(match op {' + '\n'.join(arms) + '});')
insert('                    if let Some(v) = self.scalar_binary(x, op, y) {', '                        freq.hit("+scalar");')
insert('                    let mut right = self.consume(y)?;', '                    freq.hit("+general");')
insert('                    let callee = self.consume(function)?;', '                    freq.hit("+callee");')
text = text.replace("match *args.slice(self.p) {", 'freq.hit("+strict"); match *args.slice(self.p) {')
source.write_text(text)
