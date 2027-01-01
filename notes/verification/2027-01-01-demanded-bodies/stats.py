"""Use the same probe on every top-level statistical example in filename order."""
from pathlib import Path
import shutil
import sys

root = Path(sys.argv[1])
dst = root / "stats"
dst.mkdir(exist_ok=True)
shutil.copyfile(root / "compare.py", dst / "compare.py")
s = (root / "probe.rs").read_text()
i = s.index("fn cases()")
j = s.index("// Only for the self-contained", i)
s = s[:i] + '''fn cases() -> Vec<Input> {
    let mut files: Vec<PathBuf> = fs::read_dir("examples/stats").unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension() == Some("yu".as_ref()))
        .collect();
    files.sort();
    assert_eq!(files.len(), 72);
    files.into_iter().map(|path| {
        let name = path.file_stem().unwrap().to_str().unwrap().to_string();
        input(&name, 1, [path])
    }).collect()
}

''' + s[j:]
# A single pass over all distinct clients. Do not cycle through them
# as a warm-up, or the first client will see the last one's environment.
assert s.count("for sample in 0..4") == 1
(dst / "probe.rs").write_text(s.replace("for sample in 0..4", "for sample in 0..1"))
