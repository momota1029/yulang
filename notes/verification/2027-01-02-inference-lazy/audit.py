"""Add debug-only counters to each projection experiment in an archive."""
from pathlib import Path

rows = Path("crates/yu-core/src/effect/nominal/syntax/script/rows")
p = rows.with_suffix(".rs")
s = p.read_text().replace(
    "                if direct == 1\n                    && let Ty::Product",
    """                if direct == 1
                    && std::env::var_os("NO_SLICE").is_none()
                    && let Ty::Product""", 1).replace(
    "                    g.omit_columns(skipped);",
    """                    eprintln!("HIT {}", fields.len());
                    g.omit_columns(skipped);""", 1)
assert "NO_SLICE" in s and "HIT " in s
p.write_text(s)
p = rows / "graph/direct.rs"
p.write_text(p.read_text().replace(
    "pub(super) fn logical_id", "pub(in super::super) fn logical_id"))
p = rows / "source/handler.rs"
s = p.read_text()
start = s.index("fn solve_in(")
end = s.index("    g.plan_constructions(", start)
p.write_text(s[:start] + s[start:end].replace("    mut ", "    ") +
    """    let outcome = measured(body, locals, g, dots, schedule, trial);
    eprintln!("SIZE {} {} {}", g.next_port(), g.logical_id(g.next_port()), usize::from(outcome == Some(true)));
    outcome
}

""" + s[start:].replace("fn solve_in(", "fn measured(", 1))
