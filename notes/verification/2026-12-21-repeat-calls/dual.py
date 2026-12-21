"""Compile two instrumented yu-core rlibs. Use a separate metadata key per build."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

out = Path(os.environ['OUT']).resolve()
side = sys.argv[1]
assert side in ('base', 'final')
build = (out / 'build.py').read_text()
# Reuse the precise phase locations and the try/finally restoring the worktree.
start = build.index('    link = ')
end = build.index('finally:', start)
def compile_library(root):
    cmd = ['cargo', 'rustc', '--locked', '--release', '-j4', '-p', 'yu-core',
           '--features', 'syntax,pdf', '--lib', '--message-format=json-render-diagnostics',
           '--', f'-Cmetadata=yu_{side}']
    logs = subprocess.run(cmd, cwd=root, check=True, stdout=subprocess.PIPE, text=True)
    artifacts = [json.loads(line) for line in logs.stdout.splitlines()]
    lib, = [path for a in artifacts if a['reason'] == 'compiler-artifact'
            and a['target']['name'] == 'yu_core' for path in a['filenames']
            if path.endswith('.rlib')]
    shutil.copyfile(lib, out / f'lib{side}.rlib')
    shutil.copyfile(out / 'probe.rs', out / 'instrumented.rs')

exec(build[:start] + '    compile_library(root)\n' + build[end:])
