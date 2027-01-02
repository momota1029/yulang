"""Use the same file order, check boundary and live-byte counter as before."""
from pathlib import Path
import sys

p=Path(sys.argv[1])
here=Path(__file__).resolve().parent
q=p/"alloc/probe.rs"
t=q.read_text().split("fn main() {")[0]
assert t.count("LIVE.fetch_add(size as u64, Relaxed);")==1
t=t.replace("LIVE.fetch_add(size as u64, Relaxed);",
    "let after=LIVE.fetch_add(size as u64, Relaxed)+size as u64; PEAK.fetch_max(after, Relaxed);")
q.write_text(t+"static PEAK: AtomicU64 = AtomicU64::new(0);\n"+(here/"memory.rs").read_text())
(p/"threads").mkdir()
(p/"threads/probe.rs").write_text(t+"static PEAK: AtomicU64 = AtomicU64::new(0);\n"+(here/"thread.rs").read_text())
q=p/"bench/probe.rs"
t=q.read_text()
assert t.count("let start = Instant::now();\n        let begin = cpu();")==1
t=t.replace("    let measure = |index:", """    let active=env::var_os("YU_LIFETIME").is_some();
    let measure = |index:""")
t=t.replace("        let begin = cpu();","""        let begin = cpu();
        if active {yu_core::lifetime::start();}""")
t=t.replace("        (cpu() - begin, start.elapsed().as_nanos())","""        let result=(cpu() - begin, start.elapsed().as_nanos());
        if active {yu_core::lifetime::finish();}
        result""")
t=t.replace("                        let result = lib.check_at(text.clone(), Some(file), types).unwrap();",
    """                        yu_core::lifetime::start();
                        let result = lib.check_at(text.clone(), Some(file), types).unwrap();
                        yu_core::lifetime::finish();""")
assert t.count("yu_core::lifetime::finish()")==2
(p/"meter/probe.rs").write_text(t)
(p/"threads/probe.rs").write_text(t+"static PEAK: AtomicU64 = AtomicU64::new(0);\n"+(here/"thread.rs").read_text()) if False else None
