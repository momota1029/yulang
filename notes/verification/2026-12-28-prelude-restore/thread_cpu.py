"""Linux thread CPU clock for sub-tick measurements in the separate probe."""
from pathlib import Path

manifest = Path("Cargo.toml")
manifest.write_text(manifest.read_text().replace("[dependencies]",
    '[dependencies]\nrustix = { version = "=1.1.6", features = ["time"] }'))
p = Path("src/main.rs")
s = p.read_text()
a = s.index("        fn scheduled()")
b = s.index("        let orders = ", a)
s = s[:a] + """        fn cpu() -> i64 {
            let t = rustix::time::clock_gettime(rustix::time::ClockId::ThreadCPUTime);
            t.tv_sec * 1_000_000_000 + t.tv_nsec
        }
""" + s[b:]
s = s.replace("scheduled()", "cpu()").replace(",runqueue_ns,slices", "")
s = s.replace("{ns},{},{},{}", "{ns},{}").replace("b[0]-a[0],b[1]-a[1],b[2]-a[2]", "b-a")
p.write_text(s)
