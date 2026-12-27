"""Instrument join probes in a disposable baseline checkout or count their work."""
import json
from pathlib import Path
import sys


NOMINAL = """        let structured = |i| !matches!(shapes.head(i), shape::Shape::Unknown);
        let open = self.pending.iter().any(|&(s, t)| joins[t] && structured(s) && !structured(t));
        let seed = self.pending.iter().any(|&(s, t)| {
            joins[t] && (shapes.product(s).is_some() || shapes.variant(s).is_some())
        });
        eprintln!("NOM {} {} {}", self.ports.len(), self.variants.len(), (seed && open) as u8);
        let previous = self.pending.len();
"""
FIXED = """        eprintln!("FIX {} {}", self.ports.len(), self.variants.len());
"""


def instrument(root):
    graph = root / "crates/yu-core/src/effect/nominal/syntax/script/rows/graph"
    for path, changes in [
        (graph / "joins.rs", [
            ("        // Every enum seed", NOMINAL),
            ("\n    }\n}\n\n// Project the join",
             '\n        eprintln!("REM {}", previous - self.pending.len());'),
        ]),
        (graph / "joins/fixed_products.rs", [
            ("        let root = |i| shapes.representative(i);", FIXED),
            ("        let mut separate = vec!", '        eprintln!("MIX");\n'),
        ]),
    ]:
        text = path.read_text()
        for marker, probe in changes:
            if text.count(marker) != 1 or probe in text:
                raise ValueError(f"Expected unmodified baseline at {path}")
            text = text.replace(marker, probe + marker)
        path.write_text(text)


def summarize(path):
    lines = path.read_text().splitlines()
    nominal, fixed = (
        [list(map(int, line.split()[1:])) for line in lines if line.startswith(key)]
        for key in ("NOM ", "FIX ")
    )
    removed = [int(line.split()[1]) for line in lines if line.startswith("REM ")]
    if not nominal or not fixed:
        raise ValueError("Missing probe output")
    return dict(
        task=path.stem.removeprefix("probe-"),
        nominal=len(nominal),
        nominal_ports=sum(r[0] for r in nominal),
        nominal_checks=sum(r[2] for r in nominal),
        nominal_checked_ports=sum(r[0] for r in nominal if r[2]),
        nominal_changes=sum(n > 0 for n in removed),
        removed_edges=sum(removed),
        fixed=len(fixed),
        fixed_ports=sum(r[0] for r in fixed),
        fixed_checks=lines.count("MIX"),
        variant_entries=sum(r[1] for rows in (nominal, fixed) for r in rows),
    )


if __name__ == "__main__":
    if sys.argv[1] == "--instrument":
        instrument(Path(sys.argv[2]))
    else:
        for filename in sys.argv[1:]:
            print(json.dumps(summarize(Path(filename))))
