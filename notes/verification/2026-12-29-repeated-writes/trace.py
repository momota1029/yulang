from pathlib import Path
p=Path("crates/yu-core/src/recursive/branch/vm/handlers/locals.rs")
s=p.read_text()
k='        self.undo.entry(i).or_insert_with(|| cells[i].clone());'
assert s.count(k)==1
p.write_text(s.replace(k,'''        eprintln!("WATCH {}", self.undo.contains_key(&i) as u8);
'''+k))
