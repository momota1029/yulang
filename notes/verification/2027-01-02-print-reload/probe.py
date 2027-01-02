"""Count actual column sizes and destinations in a disposable debug checkout."""
from pathlib import Path
import sys

base = Path(sys.argv[1]) / "crates/yu-core/src"
image = base / "recursive/branch/image"
cache = base / "effect/nominal/syntax/script/cache/print"


def insert(path, marker, code):
    s = path.read_text()
    assert s.count(marker) == 1, marker
    path.write_text(s.replace(marker, code + "\n" + marker))


insert(image / "tape.rs", "        rest.is_empty().then(|| Self {", """
        eprintln!("buffers {} {} {} {} {} {} {} {} {}", initializers, bodies.rows.len(), bodies.rows.capacity(),
            bodies.code.len(), bodies.code.capacity(), bodies.entries.len(), bodies.entries.capacity(),
            std::mem::size_of::<Instruction>(), std::mem::size_of::<Boundary>());""")
insert(cache.with_suffix(".rs"), "    let (sites, image) =", """
    let mut total = 0;
    let mut saved = 0;
    for step in &steps {
        if let Step::Handler(op) = step
            && let crate::recursive::branch::handlers::Op::Enter(h) = op.as_ref() {
            total+=1;
            saved+=usize::from(h.snapshot);
            if let Some(first) = h.clauses.iter().map(|c| c.entry).min()
                && h.body_end - h.first > 50000 {
                eprintln!("scope {} {} {} {}", h.body_end - h.first, h.clauses.len(), h.after-first, h.snapshot);
            }
        }
    }
    eprintln!("handlers {} {}", total,saved);
    eprintln!("columns {} {} {} {} {} {} {}", steps.len(), steps.capacity(), events.len(),
        events.capacity(), std::mem::size_of::<Step>(), std::mem::size_of::<Event>(), code.len());""")
insert(image.with_suffix(".rs"), "        if let Some(mut check) = self.scalar_initializers() {", """
        if matches!(self.bodies, BodyTable::Packed(_)) {
            let mut check: Check<Vec<Union>> = Check::default();
            let mut counts = [0;5];
            for i in self.public()..self.bodies.len() {
                let body = self.bodies.at(i);
                let e = body.entries[Base::Bool as usize].as_ref().unwrap();
                let k = if !body.entries.only_boolean() || !e.valid(&self.layouts) {1}
                    else if e.nominal.is_some() {2}
                    else if !e.calls.is_empty() {3}
                    else if !check.scalar_result(&self.layouts, body.code).is_some_and(|r| r.subset(e.returns)) {4}
                    else {0};
                if k != 0 && counts[k] < 2 {
                    eprintln!("exception {} {} {:?} {:?}", i-self.public(), k, e, &body.code[..body.code.len().min(10)]);
                }
                counts[k]+=1;
                check.globals.push(e.returns);
            }
            eprintln!("kinds {} {} {} {} {} {}", self.public(), counts[0], counts[1], counts[2], counts[3], counts[4]);
        }""")
insert(image.with_suffix(".rs"), "            self.verify_bodies(&mut check, self.public())?;", """
            if matches!(self.bodies, BodyTable::Packed(_)) { eprintln!("prefix 1"); }""")
insert(image.with_suffix(".rs"), "            self.verify_all()?;", """
            if matches!(self.bodies, BodyTable::Packed(_)) { eprintln!("prefix 0"); }""")
with (cache / "bundled.rs").open("a") as f:
    f.write("""
impl Prelude {
pub fn examine_packed_writers() {
    let data = std::fs::read(std::env::var_os("PRINT_HEADERS").unwrap()).unwrap();
    let mut bytes = &data[96..];
    let mut seen = 0;
    eprintln!();
    while !bytes.is_empty() {
        let ((key, record), rest) = postcard::take_from_bytes::<(&[u8], &[u8])>(bytes).unwrap();
        bytes = rest;
        if key.is_empty() {
            let (_, code): (&str, &[u8]) = postcard::from_bytes(record).unwrap();
            let (_, program) = postcard::take_from_bytes::<Option<Window>>(code).unwrap();
            decode(program).unwrap();
            seen += 1;
        }
    }
    assert_eq!(seen,6);
}
}
""")

(base.parent / "examples/standard_headers.rs").write_text("""
fn main() {
    yu_core::effect::nominal::syntax::Prelude::examine_packed_writers();
}
""")
