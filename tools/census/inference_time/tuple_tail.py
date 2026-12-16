"""Time the existing Rust dictionary resolver on a synthetic tuple tail."""
from pathlib import Path
import sys

import build


def instrument(src, original):
    for module, text in [
        (build.SCRIPT + "/attached", "pub(super) mod tuple_tail;"),
        (build.SCRIPT, "pub use attached::tuple_tail::measure as measure_tuple_tail;"),
    ]:
        path = src / (module + ".rs")
        original[path] = path.read_bytes()
        path.write_text(path.read_text() + "\n" + text + "\n")
    probe = src / build.SCRIPT / "attached/tuple_tail.rs"
    main = src.parent / "examples/census_time.rs"
    assert not probe.exists() and not main.exists()
    original[probe] = original[main] = None
    probe.write_bytes(Path(__file__).with_suffix(".rs").read_bytes())
    main.write_text("fn main() { yu_core::effect::nominal::syntax::script::measure_tuple_tail() }\n")


if __name__ == "__main__":
    out = Path(sys.argv[1]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    build.build("HEAD", out / "build", out / "tail", instrument_source=instrument)
