"""Track consumed PCs in a disposable build. Reuse the previous operand formatter."""
from pathlib import Path
import sys

vm = Path(sys.argv[1]) / "crates/yu-core/src/recursive/branch/vm.rs"
select = vm.with_suffix("") / "select.rs"
prior = Path(__file__).resolve().parent.parent / "2027-01-02-print-dispatch/probe.py"
formatter = prior.read_text().split('f.write(r"""')[1].split('"""')[0]
with select.open("a") as f:
    f.write(formatter)

src = vm.read_text()
for needle, replacement in [
    ("let mut prepare = true;", """let mut prepare = true;
        let mut order = Vec::<u32>::new();
        let mut hits = vec![0u64; end];"""),
    ("pc += 1;\n                let jump = match *step {", """order.push(pc as u32);
                hits[pc] += 1;
                pc += 1;
                let jump = match *step {"""),
    ("drop(view);\n                pc -= 1;", """drop(view);
                pc -= 1;
                hits[pc] -= 1;
                order.pop();"""),
    ("return Some(Exit::Return(Outcome::Value(\n                            session.result", """select::record(&exe.0, steps, &hits);
                        if let Some(file) = std::env::var_os("TRACE_STEPS") {
                            use std::io::Write;
                            let path = std::path::PathBuf::from(file).with_extension("pc");
                            let mut stream = std::io::BufWriter::new(std::fs::File::create(path).unwrap());
                            for i in order { stream.write_all(&i.to_le_bytes()).unwrap(); }
                        }
                        return Some(Exit::Return(Outcome::Value(
                            session.result"""),
]:
    assert src.count(needle) == 1, needle
    src = src.replace(needle, replacement)
vm.write_text(src)
