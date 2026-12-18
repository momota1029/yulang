"""Count syntax visits without timing the sets themselves."""
from pathlib import Path
import sys

import build


def instrument(src, original):
    def write(path, text):
        original.setdefault(path, path.read_bytes() if path.exists() else None)
        path.write_text(text)

    probe = Path(__file__).parents[1] / "2026-12-18-compile-phases/visits.rs"
    write(src / "census_probe.rs", probe.read_text())
    write(src.parent / "examples/census_time.rs", (build.HERE / "runner.rs").read_text())
    lib = src / "lib.rs"
    write(lib, lib.read_text().replace("pub mod effect;", "pub mod effect;\npub mod census_probe;"))
    product = (src / (build.SCRIPT + "/product.rs")).read_text()
    named = ("let owned;\n        let name = if let Some(name) = plain_identifier(ty)"
             if "fn named_target(" in product else "let name = identifier(ty)?;\n        let to = self")
    for name, marker, count in [
        ("product", "// §4.2. A hole can also be one component",
         '''crate::census_probe::visit("expect", ty, None);
            if ty.first_child().is_none() && plain_identifier(ty).is_some() {
                crate::census_probe::visit("bare_type", ty, None);
            }'''),
        ("product", named,
         'crate::census_probe::visit("expect_named", ty, None);'),
        ("product", "let mut parts = pat.children();",
         '''crate::census_probe::visit("bind_pattern", pat, None);
            if parameter {
                crate::census_probe::visit("bind_argument", pat, None);
            }'''),
        ("effects/callback", "let Some(plan) = self.prepare_parameter(pat)? else",
         'crate::census_probe::visit("prepare", pat, None);'),
        ("apply", "let call = Arguments::read(tail)?;",
         'crate::census_probe::visit("c_call_read", tail, None);'),
        ("apply", "let mut named_end = 0;",
         'crate::census_probe::visit("arguments_read", tail, None);'),
        ("apply", "if let Some(block) = product::argument_record(&arg) {",
         'crate::census_probe::visit("argument_value", &arg, None);'),
    ]:
        path = src / (build.SCRIPT + "/" + name + ".rs")
        text = path.read_text()
        if text.count(marker) != 1:
            raise ValueError((path, marker, text.count(marker)))
        write(path, text.replace(marker, count + "\n" + marker))


if __name__ == "__main__":
    out = Path(sys.argv[1]).resolve()
    build.build(sys.argv[2], out / "probe-target", out / sys.argv[3], instrument_source=instrument)
