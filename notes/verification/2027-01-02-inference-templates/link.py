"""Link the syntax-only probe in the selected profile."""
from pathlib import Path
import subprocess
import sys

lib, out = map(Path, sys.argv[1:3])
args = ['rustc', '--edition=2024', '-O', Path(__file__).with_name('worker.rs')]
if '--timed' in sys.argv:
    args += ['--cfg', 'timed']
for d in [lib/'deps', *lib.glob('build/*/*/out')]:
    args += ['-L', f'dependency={d}', '-L', f'native={d}']
args += ['--extern', f"yu_core={lib/'libyu_core.rlib'}"]
subprocess.run([*args, '-o', out], check=True)
