#!/usr/bin/env bash
set -euo pipefail
p=$1
mkdir "$p/control"
python3 -B notes/verification/2027-01-01-inference-reuse/allocation.py "$p/control"
python3 -B - "$p/control/alloc/probe.rs" <<'PY'
from pathlib import Path
import sys
q=Path(sys.argv[1])
s=q.read_text().split("fn main() {")[0]
s=s.replace("LIVE.fetch_add(size as u64, Relaxed);",
    "let after=LIVE.fetch_add(size as u64, Relaxed)+size as u64; PEAK.fetch_max(after, Relaxed);")
q.write_text(s+"""
static PEAK: AtomicU64 = AtomicU64::new(0);
fn main() {
    let lib=Prelude::standard().unwrap();
    let inputs: Vec<_>=env::args_os().skip(1).map(PathBuf::from)
        .map(|p|{let text:Arc<str>=fs::read_to_string(&p).unwrap().into();(p,text)}).collect();
    assert_eq!(inputs.len(),43);
    println!("run,file,live,peak");
    let initial=LIVE.load(Relaxed);
    for run in 0..2 {
        for (file,(p,text)) in inputs.iter().enumerate(){
            PEAK.store(LIVE.load(Relaxed),Relaxed);
            drop(lib.check_at(text.clone(),Some(p),false).unwrap());
            let live=LIVE.load(Relaxed) as i64-initial as i64;
            let peak=PEAK.load(Relaxed) as i64-initial as i64;
            println!("{run},{file},{live},{peak}");
        }
    }
}
""")
PY
python3 -B "$p/control/alloc/compare.py" --link "$p/build/release" "$p/control/alloc/base"
