"""Build a thread-local request counter, or join the output of two --check runs."""
import csv
from pathlib import Path
import sys

allocator = """struct Count;
#[global_allocator]
static ALLOCATOR: Count = Count;

thread_local! {
    static REQUESTS: std::cell::Cell<(u64, u64)> = const { std::cell::Cell::new((0, 0)) };
}

fn record(size: usize) {
    REQUESTS.with(|r| {
        let (n, bytes) = r.get();
        r.set((n + 1, bytes + size as u64));
    });
}

// SAFETY: The counter allocates nothing. Each pointer and layout is
// passed unchanged to the same allocator as in the original probe.
unsafe impl std::alloc::GlobalAlloc for Count {
    unsafe fn alloc(&self, layout: std::alloc::Layout) -> *mut u8 {
        record(layout.size());
        unsafe { mimalloc::MiMalloc.alloc(layout) }
    }
    unsafe fn alloc_zeroed(&self, layout: std::alloc::Layout) -> *mut u8 {
        record(layout.size());
        unsafe { mimalloc::MiMalloc.alloc_zeroed(layout) }
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: std::alloc::Layout, size: usize) -> *mut u8 {
        record(size);
        unsafe { mimalloc::MiMalloc.realloc(ptr, layout, size) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: std::alloc::Layout) {
        unsafe { mimalloc::MiMalloc.dealloc(ptr, layout) }
    }
}
"""

root = Path(sys.argv[1])
if len(sys.argv) > 2:
    source = (root / "bench/probe.rs").read_text()
    for old, new in [
        ("#[global_allocator]\nstatic ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;", allocator),
        ("let checked = lib", "REQUESTS.set((0, 0));\n                let checked = lib"),
        ('println!("{file:?} {checked:?}");', '''let (n, bytes) = REQUESTS.get();
                eprintln!("{} {n} {bytes}", file.file_name().unwrap().to_str().unwrap());
                println!("{file:?} {checked:?}");'''),
    ]:
        assert source.count(old) == 1
        source = source.replace(old, new)
    (root / "alloc/probe.rs").write_text(source)
else:
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["file", "before", "forward", "before_bytes", "forward_bytes"])
    def read(side):
        lines = (root / f"{side}.alloc").read_text().splitlines()
        assert len(lines) == 43
        return [s.split() for s in lines]
    total = [0] * 4
    for a, b in zip(read("before"), read("forward"), strict=True):
        assert a[0] == b[0]
        values = list(map(int, (a[1], b[1], a[2], b[2])))
        out.writerow([a[0], *values])
        total = [t + x for t, x in zip(total, values)]
    out.writerow(["total", *total])
