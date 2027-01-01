"""Count logical sends and physical frontier operations only in a disposable build."""
from pathlib import Path
import sys

root = Path(sys.argv[1]).resolve(strict=True)
if any((p / ".git").exists() for p in (root, *root.parents)):
    raise ValueError("use a disposable archive outside any worktree")
path = root / "crates/yu-core/src/effect/nominal/syntax/script/rows/graph/frontier.rs"
code = path.read_text()


def edit(key, value):
    global code
    if code.count(key) != 1:
        raise ValueError(key)
    code = code.replace(key, value)


# Compare the table at both boundaries, including ports not in the support.
edit("let mut raw = false;", """let mut raw = false;
        let mut scheduled = vec![false; self.ports.len()];
        let caps = |g: &Graph| g.ports.iter().map(|p| p.upper).collect::<Vec<_>>();
        eprintln!("BEGIN {} {:?}", self.ports.len(), caps(self));""")
edit("if raw {", 'if raw { eprintln!("RAW");')
edit("pending.insert(i);", """pending.insert(i);
                    scheduled[i] = true;
                    eprintln!("SEED {i}");""")
edit("let sent = self.ports[i].upper;", """let sent = self.ports[i].upper;
            assert!(sent.is_some() && std::mem::take(&mut scheduled[i]));
            eprintln!("TAKE {i} {}", self.before[i].len());""")
if "suppliers = &self.before[j];" in code:
    edit("suppliers = &self.before[j];", """suppliers = &self.before[j];
                assert!(!scheduled[j]);
                eprintln!("COPY {j} {}", suppliers.len());""")
edit("let merged = Port::meet(old, sent);", """let merged = Port::meet(old, sent);
                eprintln!("EDGE {j} {} {}", (old != merged) as u8, old.is_none() as u8);""")
edit("pending.insert(j);", """pending.insert(j);
                    eprintln!("PUT {j} {}", scheduled[j] as u8);
                    scheduled[j] = true;""")
edit("UpperDelta(RESUME.then(Vec::new))", """assert!(!scheduled.contains(&true));
        eprintln!("ENDPASS {:?}", caps(self));
        UpperDelta(RESUME.then(Vec::new))""")
path.write_text(code)
