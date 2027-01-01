"""Isolate every first check in its own fresh thread and standard environment."""
from pathlib import Path
import sys
p=Path(sys.argv[1])
for mode in ("alloc","bench"):
    path=p/mode/"probe.rs"
    s=path.read_text()
    if mode=="alloc":
        # Leave the main thread's standard environment unchanged.
        match='            let lib = Prelude::standard().unwrap();'
        assert s.count(match)==1
        s=s.replace(match,'            let lib = Prelude::load_standard().unwrap();')
    else:
        before='        let check = || {\n        let lib = Prelude::standard().unwrap();'
        assert s.count(before)==1
        s=s.replace(before,'''        let check = || {
        let fresh = input.name.starts_with("cold-").then(|| Prelude::load_standard().unwrap());
        let lib = fresh.as_ref().unwrap_or(lib);''')
        loop='    for sample in 0..4 {'
        assert s.count(loop)==1
        s=s.replace(loop,'    for sample in 0..6 {')
    path.write_text(s)
