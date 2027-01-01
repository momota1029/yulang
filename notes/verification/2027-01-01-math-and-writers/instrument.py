"""Counts in a disposable source tree. Use the same CLI flags as for PDFs."""
from pathlib import Path
import sys

root = Path(sys.argv[1]) / "crates/yu-core/src"
script = root / "effect/nominal/syntax/script"


def patch(path, old, new):
    text = path.read_text()
    assert text.count(old) == 1, old
    path.write_text(text.replace(old, new))


# A completed child prints its range before its parent.
p = script / "effects/tail.rs"
patch(p, "let bound_at = bound.pc;", "let first = self.steps.len(); let bound_at = bound.pc;")
mark = "        result\n    }\n\n    pub(in super::super) fn dictionary_body"
patch(p, mark, """
        if first < self.steps.len() {
            let r = f.body.text_range();
            let size = f.body.ancestors().last().unwrap().text_range().len();
            eprintln!("body {} {} {} {} {}", first, self.steps.len(), u32::from(size),
                u32::from(r.start()), u32::from(r.end()));
        }
""" + mark)
p = script / "cache/print.rs"
mark = "        let mut labels = sites"
patch(p, mark, """
        let mut trees = std::collections::HashSet::new();
        let mut total = 0usize;
        for site in sites.values() {
            if let host::Location::Syntax { tree, .. } = site {
                trees.insert(std::ptr::from_ref(&**tree));
                total += usize::from(tree.text_len());
            }
        }
        eprintln!("sites {} {} {}", sites.len(), trees.len(), total);
""" + mark)

p = root / "recursive/branch/vm.rs"
mark = "        let (mut pc, steps) = session.start(steps, &mut machine.stack)?;"
patch(p, mark, mark + """
        let mut visits = vec![0usize; steps.len()];
""")
mark = "            pc += 1;\n            match *step {"
patch(p, mark, "            visits[pc] += 1;\n" + mark)
mark = "                    return Some(Exit::Return(Outcome::Value(\n                        session.result(steps, machine.stack)?,"
patch(p, mark, """
                    let mut out = String::new();
                    use std::fmt::Write as _;
                    writeln!(out,"steps {}", visits.len()).unwrap();
                    for (i,n) in visits.iter().enumerate() {
                        if *n > 0 { writeln!(out,"hit {i} {n}").unwrap(); }
                    }
                    eprint!("{out}");
""" + mark)
