"""Extend the temporary census build with role resolution measurements."""
from pathlib import Path
import sys

import build
from compile_probe import compile_probe


def instrument(src, original):
    build.instrument(src, original)

    def patch(name, *changes):
        path = src / (name + ".rs")
        original.setdefault(path, path.read_bytes())
        text = path.read_text()
        for marker, replacement in changes:
            if text.count(marker) != 1:
                raise ValueError((path, marker))
            text = text.replace(marker, replacement)
        path.write_text(text)

    # Keep the regular census ABI and timing reports unchanged.
    patch("census_probe",
          ("    Display,", "    Display,\n    Evidence,"),
          ("ns: [u64; 7]", "ns: [u64; 8]"),
          ("calls: [u64; 7]", "calls: [u64; 8]"),
          ("constraints: [u64; 6]", "constraints: [u64; 9]"))
    # Include a hit on an already completed root in the resolution time.
    path = build.SCRIPT + "/attached/evidence"
    start = ("    let goal = (env.identity(input), role, key);"
             if "fn resolve_in<" in (src / (path + ".rs")).read_text()
             else "    let rule = match env.lookup(input, role, key)? {")
    patch(path,
          (start,
           """    use crate::census_probe::{count, enter, Phase};
    let _scope = enter(Phase::Evidence);
    count(6);
""" + start),
          ("            let t = env.premise(frame.input, need, key)?;",
           "            count(7);\n            let t = env.premise(frame.input, need, key)?;"),
          ("                match env.lookup(t, need.role.id, key)? {",
           "                count(8);\n                match env.lookup(t, need.role.id, key)? {"))


if __name__ == "__main__":
    out = Path(sys.argv[1]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    build.build("HEAD", out / "build", out / "candidate", instrument_source=instrument)
    compile_probe(out / "build", "yumark.rs", out / "bench", ["yu_core", "serde_json"])
