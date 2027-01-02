"""Instrument only a private archive already prepared by inference-local."""
from pathlib import Path
import sys

root = Path(sys.argv[1]).resolve(strict=True)
if any((p / ".git").exists() for p in (root, *root.parents)):
    raise ValueError("expected a private archive")
rows = root / "crates/yu-core/src/effect/nominal/syntax/script/rows"
construction = rows / "graph/casts/construction.rs"
results = rows / "source/result_calls.rs"


def edit(p, old, new):
    text = p.read_text()
    assert text.count(old) == 1, (p, old, text.count(old))
    p.write_text(text.replace(old, new))


edit(construction, '        link.without_test_reads(|| {', '''
        eprintln!("SEARCH {} {} {} {} {} {}", uses.position, users.len(),
            self.inferred_cell.is_some() as u8, self.has_top as u8, self.ports.len(),
            d.missed_slot.get() as u8);
        let found = link.without_test_reads(|| {''')
preview = rows / "source/preview.rs"
if preview.exists():
    results = preview
    edit(construction, '            })\n        })\n    }\n\n    pub(in super::super::super) fn plan_constructions', '''
            })
        });
        eprintln!("RESULT {} {} {}", found.is_some() as u8,
            found.as_ref().is_some_and(|g| g.has_top) as u8, d.missed_slot.get() as u8);
        found
    }

    pub(in super::super::super) fn plan_constructions''')
    with (rows / "graph.rs").open("a") as f:
        f.write("""
impl Graph {
    pub(super) fn record_attempt(&self, end: usize, valid: Option<bool>, d: &Driver<'_>) {
        eprintln!("CHECK {} {:?} {} {} {}", end, valid, self.ports.len(),
            self.has_top as u8, d.missed_slot.get() as u8);
    }
}
""")
    if "saved = state.save" in results.read_text():
        edit(results, '                    saved = state.save(d, &mut graph, mid);',
             '                    saved = state.save(d, &mut graph, mid);\n'
             '                    if saved.is_some() { eprintln!("MIDPOINT"); }')
    edit(results, '            let valid = state.solve(d, &mut graph);', '''
            eprintln!("REUSED {} {}", start, next.is_some() as u8);
            let valid = state.solve(d, &mut graph);
            graph.record_attempt(end, valid, d);''')
    edit(results, '        handler::solve_body(d, &HashMap::new(), graph, self.dots, &mut self.schedule)', '''
        eprintln!("SOLVING {} {} {} {} {}", self.dots.len(), d.missed_slot.get() as u8,
            self.schedule.waiting as u8, self.schedule.invalid.is_some() as u8,
            self.schedule.missing.is_some() as u8);
        handler::solve_body(d, &HashMap::new(), graph, self.dots, &mut self.schedule)''')
else:
    edit(construction, '''            best
        })''', '''            best
        });
        eprintln!("RESULT {} {} {}", found.is_some() as u8,
            found.as_ref().is_some_and(|g| g.has_top) as u8, d.missed_slot.get() as u8);
        found''')
    edit(construction, '                (valid == Some(true)).then_some(graph)', '''
                eprintln!("CHECK {} {:?} {} {} {}", end, valid, graph.ports.len(),
                    graph.has_top as u8, d.missed_slot.get() as u8);
                (valid == Some(true)).then_some(graph)''')
edit(construction, '                self.restore_cell_row(d, &mut centers, &future);', '''
                eprintln!("APPLY {} {} {} {}", self.ports.len(), self.has_top as u8,
                    centers.len(), self.structured_cell() as u8);
                self.restore_cell_row(d, &mut centers, &future);''')
edit(construction, '                self.apply_literal_tops(&centers, &future);', '''
                self.apply_literal_tops(&centers, &future);
                eprintln!("APPLIED {} {}", self.ports.len(), self.has_top as u8);''')
edit(construction, '                            let mut future = self.later_constraints(d, uses)?;', '''
                            eprintln!("CAST");
                            let mut future = self.later_constraints(d, uses)?;''')
edit(results, '        for (pos, node) in subsequent {', '''
        for (pos, node) in subsequent {
            eprintln!("USER {pos} {:?} {}", node.kind(), d.missed_slot.get() as u8);''')
if not preview.exists():
    edit(results, '        handler::solve_body(d, &locals, self, dots, &mut schedule)', '''
        eprintln!("SOLVING {} {} {} {} {}", dots.len(), d.missed_slot.get() as u8,
            schedule.waiting as u8, schedule.invalid.is_some() as u8,
            schedule.missing.is_some() as u8);
        handler::solve_body(d, &locals, self, dots, &mut schedule)''')
