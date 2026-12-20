"""Instrument the same constraint passes in a disposable checkout of either revision."""
import os
from pathlib import Path
import subprocess
import sys

out = Path(os.environ['OUT']).resolve()
root = out / ('old' if sys.argv[1] == 'base' else 'tree')
assert (root / '.git').is_file()
sys.path.insert(0, str(root / 'notes/verification/2026-12-21-compiler-phases'))
import instrument as probe

probe.PHASES = 'Front Seed Align Split Closure Width Values'.split()
src = root / 'crates/yu-core/src'
graph = src / (probe.SCRIPT + '/rows/graph.rs')
text = graph.read_text()
for marker, phase, end in [
    ('let mut width = width::Width::new(self);', 'Seed', None),
    ('if !self.align_products(&mut width)? {', 'Align', None),
    ('self.split_join_bounds();', 'Split', None),
    ('let mut shapes = shape::Classes::new(', 'Closure', 'self.resolve_elements(&mut shapes)?;'),
    ('Some(width.finish(self))', 'Width', None),
]:
    timer = f'let _{phase.lower()} = crate::census_probe::enter(crate::census_probe::Phase::{phase});\n'
    text = probe.replace(text, marker, timer + marker)
    if end:
        text = probe.replace(text, end, 'drop(_closure); drop(_split);\n' + end)
text = probe.replace(text, 'fn finish_values(&mut self) -> Option<bool> {',
                     'fn finish_values(&mut self) -> Option<bool> {\nlet _values = crate::census_probe::enter(crate::census_probe::Phase::Values);')
lib = src / 'lib.rs'
timer = src / 'census_probe.rs'
assert not timer.exists()
runner = out / 'probe.rs'
files = {graph: text, timer: probe.clock(root), runner: probe.runner(runner.read_text()),
         lib: probe.replace(lib.read_text(), 'pub mod effect;', 'pub mod effect;\npub mod census_probe;')}
backup = {p:p.read_bytes() if p.exists() else None for p in files}
try:
    for p,t in files.items():
        p.write_text(t)
    link = (out / 'link.sh').read_text().replace('cd "$OUT/tree"', 'cd "$BUILD_ROOT"')
    subprocess.run(['bash', '-c', link, 'link.sh', sys.argv[1]], cwd=root, env=dict(os.environ, BUILD_ROOT=str(root)), check=True)
finally:
    for p,t in backup.items():
        if t is None:
            p.unlink()
        else:
            p.write_bytes(t)
