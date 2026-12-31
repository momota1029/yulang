"""Count physical ports and omitted stages in a disposable git archive."""

import runpy
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[1]
prior = root / "2026-12-31-symbolic-opening" / "work.py"
main = root / "2026-12-31-main-inference" / "work.py"


def stages(script, insert, step):
    runpy.run_path(str(prior))["stages"](script, insert, step)
    rows = script / "rows"
    insert(
        rows / "graph.rs",
        "pub fn port(&mut self) -> Id {",
        step("value_bytes", "std::mem::size_of::<Port>()"),
    )
    direct = rows / "graph/direct.rs"
    if direct.is_file():
        insert(
            direct,
            "fn direct_stage(&mut self, a: Arrow) -> CallTarget {",
            step("direct_stage"),
        )


if __name__ == "__main__":
    runpy.run_path(str(main))["prepare"](Path(sys.argv[1]), stages)
