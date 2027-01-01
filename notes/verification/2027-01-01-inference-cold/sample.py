"""Prepare a sampling version of the allocation counter, Linux/glibc only."""
from pathlib import Path
import sys

p = Path(sys.argv[1])
trace = p / "trace"
trace.mkdir(exist_ok=True)
src = (p / "alloc/probe.rs").read_text()
src = src.replace("fn record(size: usize) {", r"""
static SAMPLE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

fn record(size: usize) {
    if SAMPLE.load(Relaxed) && REQUESTS.load(Relaxed) % 233 == 17 && SAMPLE.swap(false, Relaxed) {
        // Fixed record on stderr. Avoid allocating from the Rust allocator.
        // SAFETY: glibc receives space for 24 frames. All bytes are initialized.
        let mut record = [0usize; 25];
        record[0] = size;
        unsafe {
            libc::backtrace(record.as_mut_ptr().add(1).cast(), 24);
            libc::write(2, record.as_ptr().cast(), std::mem::size_of_val(&record));
        }
        SAMPLE.store(true, Relaxed);
    }""").replace("        drop(lib.check_at", "        SAMPLE.store(true, Relaxed);\n        drop(lib.check_at")
src = src.replace("        let count =", "        SAMPLE.store(false, Relaxed);\n        let count =")
(trace / "probe.rs").write_text(src)
linker = (p / "alloc/compare.py").read_text()
linker = linker.replace('["rustc", "--edition=2024"', '["rustc", "-C", "relocation-model=static", "--edition=2024"')
(trace / "compare.py").write_text(linker)
