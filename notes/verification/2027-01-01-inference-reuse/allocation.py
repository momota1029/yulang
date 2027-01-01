"""Extend the allocation counter with net live bytes relative to the prelude."""
from pathlib import Path
import shutil
import sys

out = Path(sys.argv[1]) / "alloc"
out.mkdir(exist_ok=True)
folder = Path("notes/verification")
src = (folder / "2026-12-31-symbolic-opening/alloc.rs").read_text()
shutil.copyfile(folder / "2026-12-31-propagation/compare.py", out / "compare.py")
for old, new in [
    ("struct Counting;", "struct Counting;\nstatic LIVE: AtomicU64 = AtomicU64::new(0);"),
    ("    REQUESTS.fetch_add", "    LIVE.fetch_add(size as u64, Relaxed);\n    REQUESTS.fetch_add"),
    ("        unsafe { mimalloc::MiMalloc.dealloc", "        LIVE.fetch_sub(layout.size() as u64, Relaxed);\n        unsafe { mimalloc::MiMalloc.dealloc"),
    ("        record(size);", "        LIVE.fetch_sub(layout.size() as u64, Relaxed);\n        record(size);"),
    ('    println!("case,stage,events,units");', '''    println!("case,stage,events,units,live_delta");
    let initial = LIVE.load(Relaxed);'''),
    ('drop(lib.check_at(src, Some(&file), false)', 'drop(lib.check_at(src, Some(&file), file.ends_with("weak.yu"))'),
    ('{count},{bytes}");', '{count},{bytes},{}", LIVE.load(Relaxed) as i64 - initial as i64);'),
]:
    assert src.count(old) == 1
    src = src.replace(old, new)
(out / "probe.rs").write_text(src)
