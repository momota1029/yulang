"""Observe both propagation loops, outside cfg(test), in a disposable git archive."""
from pathlib import Path
import sys

root = Path(sys.argv[1]).resolve(strict=True)
if any((p / ".git").exists() for p in (root, *root.parents)):
    raise ValueError("expected a disposable archive outside all worktrees")
g = root / "crates/yu-core/src/effect/nominal/syntax/script/rows/graph"


def edit(name, anchor, replacement):
    p = g / (name + ".rs")
    code = p.read_text()
    if code.count(anchor) != 1:
        raise ValueError(f"unexpected anchor in {p}: {anchor}")
    p.write_text(code.replace(anchor, replacement))


# Keep the previous closure with its delta, independent of the graph address.
edit("upper_delta", "struct UpperDelta(pub(super) Option<Vec<Id>>);",
     """struct UpperDelta(pub(super) Option<Vec<Id>>, Vec<(Option<Bound>, Vec<Id>)>);

impl UpperDelta {
    pub(super) fn measured(stack: Option<Vec<Id>>, g: &Graph) -> Self {
        let mut delta = Self(stack, Vec::new());
        delta.remember(g);
        delta
    }

    fn remember(&mut self, g: &Graph) {
        if self.0.is_some() {
            self.1 = g.ports.iter().enumerate()
                .map(|(i, p)| (p.upper, g.before[i].to_vec())).collect();
        }
    }

    fn inspect(&self, g: &Graph, work: &[Id]) {
        for &i in work {
            let now = &g.before[i];
            let cap = g.ports[i].upper;
            let kind = match self.1.get(i) {
                None => "fresh",
                Some((old, _)) if *old != cap => "tightened",
                Some((_, row)) if now == row => "same",
                Some((_, row)) if now.starts_with(row) => "extended",
                _ => "replaced",
            };
            let due = now.iter().filter(|&&j| {
                let old = g.ports[j].upper;
                Port::meet(old, cap) != old
            }).count();
            let prefix = self.1.get(i).filter(|(_, row)| now.starts_with(row))
                .map_or(0, |(_, row)| row.len());
            eprintln!("S {kind} {} {due} {prefix}", now.len());
        }
    }
}""")
edit("frontier", "UpperDelta(RESUME.then(Vec::new))",
     "UpperDelta::measured(RESUME.then(Vec::new), self)")
edit("upper", "UpperDelta(canonical.then_some(work))",
     "UpperDelta::measured(canonical.then_some(work), self)")
key = 'let work = self.seeds().expect("resuming a canonical upper pass");'
edit("upper_delta", key, '''let queued = self.0.as_ref().unwrap().len();
        ''' + key + '''
        eprintln!("P resume {} {queued}", work.len());
        self.inspect(g, &work);''')
edit("upper_delta", "        ));\n        #[cfg(test)]", """        ));
        self.remember(g);
        #[cfg(test)]""")
edit("frontier", "let mut raw = false;", "let mut seeds = 0; let mut caps = 0; let mut raw = false;")
edit("frontier", "for (i, port) in self.capped_ports() {",
     "for (i, port) in self.capped_ports() { caps += 1;")
edit("frontier", "pending.insert(i);", "seeds += 1; pending.insert(i);")
edit("upper", "let work = self.send_upper(", '''eprintln!("P ordered {} 0", work.len());
        let work = self.send_upper(''')
for file, pop in [("frontier", "pending.take()"), ("upper", "work.pop()")]:
    key = f"while let Some(i) = {pop} {{"
    start = 'eprintln!("P initial {seeds} {caps}");' if file == "frontier" else ""
    edit(file, key, start + "\n        " + key + '''
            eprintln!("V {i} {}", self.before[i].len());''')
    key = "let merged = Port::meet(old, sent);"
    edit(file, key, key + '''
                eprintln!("E {j} {} {} {}", (old != merged) as u8,
                          (old == sent) as u8, old.is_none() as u8);''')

# The equal-cap shortcut still reads an edge but performs no meet or write.
fast = "if old == sent {"
if fast in (g / "frontier.rs").read_text():
    edit("frontier", fast, fast + '\n                    eprintln!("E {j} 0 1 0");')
