"""Add two Linux sampling calls to the example in a clean disposable checkout."""
from pathlib import Path

timing = Path('crates/yu-core/examples/math_pdf/timing.rs')
s = timing.read_text()
call = '            let now = Instant::now();'
assert s.count(call) == 1
s = s.replace(call, '''            if stage == "prelude" {
                // SAFETY: the single-shot example records one pair on the main thread.
                unsafe { paths_start() };
            }
            let now = Instant::now();
            if stage == "compile" {
                // SAFETY: measurements are complete before the report reads them.
                unsafe { paths_end() };
            }''')
timing.write_text(s + '''
unsafe extern "C" {
    fn paths_start();
    fn paths_end();
}
''')
