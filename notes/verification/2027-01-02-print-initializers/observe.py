"""Count checked shapes and mask queries in an isolated copy of the baseline."""
from pathlib import Path
import sys

root = Path(sys.argv[1]) / "crates/yu-core/src"
branch = root / "recursive/branch"
cache = root / "effect/nominal/syntax/script/cache/print/bundled.rs"


def change(path, old, new):
    text = path.read_text()
    assert text.count(old) == 1
    path.write_text(text.replace(old, new))


# Look only at successfully linked scalar prefixes, before step preparation.
change(branch / "image.rs", "self.verify_bodies(&mut check, self.public())?;", """
            self.verify_bodies(&mut check, self.public())?;
            if matches!(self.bodies, BodyTable::Packed(_)) {
                use super::short::Short;
                use Instruction::*;
                let mut counts = [0usize; 4];
                for i in self.public()..self.bodies.len() {
                    let leaf = |op: &Instruction, _| match op {
                        Push(_) | Load(0) => Some(()),
                        Capture(n) if *n < i - self.public() => Some(()),
                        _ => None,
                    };
                    counts[match Short::read(self.bodies.at(i).code, leaf) {
                        Some(Short::Atom(_)) => 0,
                        Some(Short::Binary(..)) => 1,
                        Some(Short::Select(..)) => 2,
                        None => 3,
                    }] += 1;
                }
                eprintln!("verified {} {} {} {} {}", check.globals.len(),
                    counts[0], counts[1], counts[2], counts[3]);
            }""")
change(branch / "vm.rs", """        Self::validate_steps(
            Some(self),
            self.executable.0.initializers,
            self.solved_types(),
            steps,
            kind,
        )""", """
        let reads = std::cell::Cell::new(0usize);
        let mask = self.solved_types();
        let result = Self::validate_steps(
            Some(self), self.executable.0.initializers,
            |i| { reads.set(reads.get()+1); mask(i) }, steps, kind,
        );
        if matches!(self.image().bodies, super::image::BodyTable::Packed(_)) {
            eprintln!("validated {} {} {result}", steps.len(), reads.get());
        }
        result""")
with cache.open("a") as f:
    f.write("""
#[test]
fn observe_standard_writers() {
    let mut out = Vec::new();
    Prelude::standard().unwrap().append_standard_prints(&mut out).unwrap();
    assert!(!out.is_empty());
}
""")
