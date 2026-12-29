"""Extend the disjoint timers on an unpacked temporary tree. Keep row timers nested."""
from pathlib import Path
from runpy import run_path
import sys

previous = Path(__file__).resolve().parents[1] / "2026-12-30-typesetting-costs/instrument.py"
if len(sys.argv) == 2:
    run_path(str(previous))
repo = Path(sys.argv[1])/"crates/yu-core/src"
base = repo/"effect/nominal/syntax"
cli = repo/"bin/yuami.rs"
source = cli.read_text()
prep = 'let input = input.for_print();'
assert source.count(prep) == 1
source = source.replace(prep, 'let input = { mark_end("prelude"); input.for_print() };')
source = source.replace('mark_end("prelude");\n', 'mark_end("restore");\n')
assert 'mark_end("restore");' in source
cli.write_text(source)

scopes = {
    "rows": ("rows", "solve_with"),
    "component": ("rows/source", "solve_component"),
    "align": ("rows/graph", "align_with_cut"),
    "joins": ("rows/graph/joins", "split_join_bounds"),
    "width": ("rows/graph/width", "finish"),
    "values": ("rows/graph", "finish_values"),
    "dictionaries": ("rows/graph", "resolve_dictionaries"),
    "route": ("rows/graph/routes", "propagate"),
    "demands": ("rows/graph/width", "propagate_structured_demands"),
    "bodies": ("effects/tail", "function_body"),
}
path = 'crate::effect::nominal::syntax::script'
for i, (key, (name, fn)) in enumerate(scopes.items()):
    target = base/"script"/(name+".rs")
    txt = target.read_text()
    anchor = "fn " + fn + "("
    assert txt.count(anchor) == 1, name
    pos = txt.index("{", txt.index(anchor)) + 1
    txt = txt[:pos]+f"\nlet _print_time = {path}::StageTime::start({i});\n"+txt[pos:]
    target.write_text(txt)

main = base/"script.rs"
txt = main.read_text()
assert txt.count('mark_end("code");') == 1
txt = txt.replace('mark_end("code");', 'mark_end("code"); StageTime::report();')
labels = ",".join('"'+k+'"' for k in scopes)
txt += """
struct StageTime(usize, std::time::Instant);
type Total = std::sync::atomic::AtomicU64;
const RELAXED: std::sync::atomic::Ordering = std::sync::atomic::Ordering::Relaxed;
static LABELS: [&str; N] = [LABELS_HERE];
const N: usize = SIZE_HERE;
static NANO: [Total; N] = [const {Total::new(0)}; N];
static CALLS: [Total; N] = [const {Total::new(0)}; N];
static DEPTH: [Total; N] = [const {Total::new(0)}; N];

impl StageTime {
    fn start(i: usize) -> Self {
        CALLS[i].fetch_add(1, RELAXED);
        DEPTH[i].fetch_add(1, RELAXED);
        Self(i, std::time::Instant::now())
    }

    fn report() {
        for i in 0..N {
            assert_eq!(DEPTH[i].load(RELAXED), 0);
            eprintln!("scope_ns {} {} {}", LABELS[i], NANO[i].load(RELAXED), CALLS[i].load(RELAXED));
        }
    }
}

impl Drop for StageTime {
    fn drop(&mut self) {
        if DEPTH[self.0].fetch_sub(1, RELAXED) == 1 {
            NANO[self.0].fetch_add(self.1.elapsed().as_nanos() as u64, RELAXED);
        }
    }
}
""".replace("LABELS_HERE", labels).replace("SIZE_HERE", str(len(scopes)))
main.write_text(txt)
