"""Record each dispatched PC and its operands in a disposable debug checkout."""
from pathlib import Path
import sys

vm = Path(sys.argv[1]) / "crates/yu-core/src/recursive/branch/vm.rs"
select = vm.with_suffix("") / "select.rs"
src = vm.read_text()
mark = "                pc += 1;\n                let jump = match *step {"
assert src.count(mark) == 1
vm.write_text(src.replace(mark, """                hits[pc] += 1;
""" + mark).replace("let (mut pc, steps) = session.start(steps, &mut machine.stack)?;",
"""let (mut pc, steps) = session.start(steps, &mut machine.stack)?;
        let mut hits = vec![0u64; steps.len()];""").replace(
"                        return Some(Exit::Return(Outcome::Value(\n                            session.result",
"""                        select::record(&exe.0, steps, &hits);
                        return Some(Exit::Return(Outcome::Value(
                            session.result"""))
with select.open("a") as f:
    f.write(r"""
pub(super) fn record(image: &Image, steps: &[Step], hits: &[u64]) {
    use std::io::Write;
    let Some(path) = std::env::var_os("TRACE_STEPS") else { return };
    let mut log = std::io::BufWriter::new(std::fs::OpenOptions::new()
        .create(true).append(true).open(path).unwrap());
    writeln!(log,"session {}",steps.len()).unwrap();
    for (step, n) in steps.iter().zip(hits) {
        let source = |s, to| match s {
            Source::Cell(i) => format!("r{i}"),
            Source::Bit(b) => format!("{b}"),
            Source::Literal(i) => match literal(image, to as usize, i).unwrap() {
                Value::Bit(b) => format!("{b}"),
                Value::Num(n) => format!("n{n}"),
                Value::Float(_) => "float".into(),
                Value::Text(_) => "text".into(),
                Value::Rat(_) => "rat".into(),
            }
        };
        write!(log, "{n} ").unwrap();
        match step {
            Step::Assign(a) => writeln!(log, "Assign r{} {} {} {}",a.to,
                a.test.map_or(String::from("-"),|t| format!("r{t}")),
                source(a.sources[0],a.to), source(a.sources[1],a.to)),
            Step::Binary(b) => writeln!(log, "Binary r{} {:?} {} {}",b.to,b.op,
                source(b.inputs[0],b.to),source(b.inputs[1],b.to)),
            Step::Unless{test,target} => writeln!(log, "Unless r{test} {target}"),
            Step::Jump(t) => writeln!(log,"Jump {t}"),
            Step::Eval(i) => writeln!(log,"Eval r{i}"),
            Step::Set{to,from} => writeln!(log,"Set r{to} r{from}"),
            Step::Select(s) => match s.as_ref() {
                Selection::Pairs(p) => writeln!(log, "Pairs r{} {} {} {}",p.first,p.fields.len(),
                    p.test.map_or(String::from("-"),|t| format!("r{t}")),p.lists),
                Selection::Rows(r) => writeln!(log,"Rows {}",r.width()),
            },
            Step::EvalRange{start,end} => writeln!(log,"Range r{start} {}",end-start),
            Step::List(l) => writeln!(log,"List r{} {}",l.to,match l.op {
                lists::Op::Read(..) => "read", lists::Op::Walk(..) => "walk",
                lists::Op::Length(..) => "len", lists::Op::Alias(..) => "alias",
                lists::Op::Select{..} => "select", lists::Op::Append(..) => "append",
                lists::Op::Pack(..) => "pack", _ => "other",
            }),
            Step::Handler(_) => writeln!(log,"Handler"),
            Step::Primitive(_) => writeln!(log,"Primitive"),
            Step::Switch{index,..} => writeln!(log,"Switch r{index}"),
            _ => writeln!(log,"Other"),
        }.unwrap();
    }
}
""")
