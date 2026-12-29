"""Instrument a disposable checkout. Keep counters out of release measurements."""
from pathlib import Path

root = Path('crates/yu-core/src/recursive/branch')
p = root / 'compile.rs'
s = p.read_text()
# Both function and scalar linking have produced the final image here.
marker = '        Ok(Program {'
assert s.count(marker) == 1
p.write_text(s.replace(marker, '''        let encoded = serde_json::to_vec(&executable.0).unwrap();
        let image: super::Image = serde_json::from_slice(&encoded).unwrap();
        image.link().unwrap();
        std::fs::write(std::env::var_os("YU_IMAGE").unwrap(), encoded).unwrap();
''' + marker))

p = root / 'infer.rs'
s = p.read_text()
start = s.index('    pub(super) fn solve_module(')
i = s.index('        let mut work = Vec::new();', start)
n = 'pending.len()' if 'pending: &[(usize, Precision)]' in s[start:i] else 'pending.iter().map(Vec::len).sum::<usize>()'
p.write_text(s[:i] + '''        eprintln!("bodies {} cells {} pending {}", code.len(), self.len(), ''' + n + ''');
''' + s[i:])
