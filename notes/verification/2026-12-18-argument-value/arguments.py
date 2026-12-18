"""Find syntactic repetition and changes in protection at strict arguments."""
from pathlib import Path
import sys

import build


def instrument(src, original):
    def write(path, text):
        original[path] = path.read_bytes() if path.exists() else None
        path.write_text(text)

    def replace(name, before, after):
        path = src / (name + ".rs")
        text = path.read_text()
        if text.count(before) != 1:
            raise ValueError((path, before, text.count(before)))
        write(path, text.replace(before, after))

    probe = Path(__file__).parents[1] / "2026-12-18-compile-phases/visits.rs"
    write(src / "census_probe.rs", probe.read_text())
    write(src.parent / "examples/census_time.rs", (build.HERE / "runner.rs").read_text())
    replace("lib", "pub mod effect;", "pub mod effect;\npub mod census_probe;")
    replace(build.SCRIPT + "/apply", """
        if let Some(block) = product::argument_record(&arg) {
            return self.record(env, &block);
        }
        Ok(self.expr(env, &arg)?.protected(env))""", """
        use crate::census_probe::visit;
        visit("all", &arg, None);
        if let Some(block) = product::argument_record(&arg) {
            visit(if block == arg { "direct_record" } else { "wrapped_record" }, &arg, None);
            return self.record(env, &block);
        }
        let shape = if arg.first_child().is_none() {
            "leaf"
        } else if arg.first_child().is_some_and(|n| n.kind() == K::BracedStatementBlockExpression) {
            "block_candidate"
        } else { "other_parent" };
        visit(shape, &arg, None);
        let result = self.expr(env, &arg)?;
        let protection = match &result {
            Data::Restricted(..) => "restricted",
            Data::Function(_) => "function",
            Data::Partial(p) if !p.protected => "partial",
            _ => "unchanged",
        };
        visit(protection, &arg, None);
        Ok(result.protected(env))""")


if __name__ == "__main__":
    out = Path(sys.argv[1]).resolve()
    build.build(sys.argv[2], out / "probe-target", out / "values", instrument_source=instrument)
