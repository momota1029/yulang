"""Time calls, if and case within the existing compile-to-entry probe."""
import os
from pathlib import Path
import re
import subprocess
import sys

out = Path(os.environ['OUT']).resolve()
root = out / ('old' if sys.argv[1] == 'base' else 'tree')
assert (root / '.git').is_file()
sys.path.insert(0, str(root / 'notes/verification/2026-12-21-compiler-phases'))
import instrument as probe

probe.PHASES = 'Front Specialize Conditional Case Backend'.split()
src = root / 'crates/yu-core/src'
lib = src / 'lib.rs'
timer = src / 'census_probe.rs'
assert not timer.exists()
runner = out / 'probe.rs'
files = {timer: probe.clock(root), runner: probe.runner(runner.read_text()),
         lib: probe.replace(lib.read_text(), 'pub mod effect;', 'pub mod effect;\npub mod census_probe;')}
for module, method, phase in [
    (probe.SCRIPT + '/apply', 'finish', 'Specialize'),
    (probe.SCRIPT + '/control', 'conditional', 'Conditional'),
    (probe.SCRIPT + '/control', 'case', 'Case'),
    (probe.BRANCH, 'compile', 'Backend'),
]:
    path = src / (module + '.rs')
    text = files.get(path) or path.read_text()
    signature, = re.findall(r'\bfn ' + method + r'\b[^{]*\{', text)
    enter = f'\nlet _time = crate::census_probe::enter(crate::census_probe::Phase::{phase});\n'
    files[path] = probe.replace(text, signature, signature + enter)
backup = {p: p.read_bytes() if p.exists() else None for p in files}
try:
    for p, text in files.items():
        p.write_text(text)
    link = (out / 'link.sh').read_text().replace('cd "$OUT/tree"', 'cd "$BUILD_ROOT"')
    subprocess.run(['bash', '-c', link, 'link.sh', sys.argv[1]], cwd=root,
                   env=dict(os.environ, BUILD_ROOT=str(root)), check=True)
finally:
    for p, text in backup.items():
        if text is None:
            p.unlink()
        else:
            p.write_bytes(text)
