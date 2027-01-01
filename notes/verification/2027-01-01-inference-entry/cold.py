"""Count both fresh threads and the usual same-thread suite."""
from pathlib import Path
import sys

f = Path(sys.argv[1]) / "alloc/probe.rs"
src = f.read_text()
before = src.index("    let initial =")
loop = src.index("    for file in", before)
body = src.index("        let src:", loop)
end = src.index("    }\n}", body)
shared = src[body:end].replace('{name},alloc,', '{name},{stage},')
f.write_text(src[:before] + '''
    let check = |lib: &Prelude, file: PathBuf, stage: &str, initial: u64| {
''' + shared + '''    };
    for file in env::args_os().skip(1).take(3).map(PathBuf::from) {
        std::thread::scope(|s| s.spawn(|| {
            let lib = Prelude::standard().unwrap();
            check(&lib, file, "cold", LIVE.load(Relaxed));
        }).join().unwrap());
    }
''' + src[before:body] + '''        check(&lib, file, "alloc", initial);
''' + src[end:])
