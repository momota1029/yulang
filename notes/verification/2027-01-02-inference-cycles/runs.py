"""Instrument the base DFS before adding the general counters in ../...-shapes/trace.py."""
from pathlib import Path
import sys

p = Path(sys.argv[1]) / "src/crates/yu-core/src/effect/nominal/syntax/script/rows/shape.rs"
s = p.read_text()


def replace(old, new):
    global s
    assert s.count(old) == 1, old
    s = s.replace(old, new)


replace("let mut resume = Resume::Start;", """
    let mut resume = Resume::Start;
    let mut run = 0usize;
""")
replace("marks[i] = Mark::Active;", """
    if resume != Resume::Start {
        assert!(marks[i] == Mark::Active);
    }
    marks[i] = Mark::Active;""")
replace("(marks[j] != Mark::Done", """
    if marks[j] == Mark::Done {hit!(skip_done);}
    if matches!(self.shape[j], Slot::Unknown | Slot::Product(None)) {hit!(terminal);}
    (marks[j] != Mark::Done""")
replace("marks[i] = Mark::Done;", """
    if resume == Resume::Start { hit!(no_descent); }
    marks[i] = Mark::Done;
    if matches!(path.last(), Some((_, Resume::Finish))) {
        run += 1;
    } else if run != 0 {
        match run {
            1 => hit!(single),
            2 => hit!(pair),
            3 => hit!(triple),
            _ => hit!(four_plus),
        }
        hit!(total_length, run);
        match path.last() {
            None => hit!(to_end),
            Some((_, Resume::Output)) => hit!(to_output),
            Some((_, Resume::Fields)) => hit!(to_fields),
            _ => unreachable!(),
        }
        run = 0;
    }""")
p.write_text(s)
