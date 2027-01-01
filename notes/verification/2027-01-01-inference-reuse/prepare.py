"""Add bounded stress cases and independent first opens to the 43-input comparison."""
from pathlib import Path
import shutil
import sys

out = Path(sys.argv[1])
inputs = out / "inputs"
bench = out / "bench"
bench.mkdir(exist_ok=True)
suite = Path("notes/verification/2026-12-31-main-inference")
shutil.copyfile(suite.parent / "2026-12-31-propagation/compare.py", bench / "compare.py")

# Keep the second coordinate unchanged while the first needs a fresh cell.
for name, width in (("small", 2), ("wide", 72)):
    values = ",".join(map(str, range(width)))
    lines = ["my f0 x = (builtin::int_mod x.0 17, x.1)"]
    for i in range(10):
        lines.append(f"my f{i+1} x = f{i} (f{i} x)")
    lines.append(f"say: (f10 (1+2,({values}))).0")
    (inputs / f"{name}.yu").write_text("\n".join(lines) + "\n")

(inputs / "weak.yu").write_text("my keep x y = y\n" + "".join(
    f"pub p{i} = keep (0+{i})\n" for i in range(1024)))
items = ",".join(["x"] * 256)
reads = ",".join(f"p.{i}" for i in range(64))
(inputs / "fields.yu").write_text(f"our f x = {{my p = ({items}); ({reads})}}\nsay: f 2\n")

probe = (suite / "probe.rs").read_text()
for before, after in [
    ('    cases\n}', '''    for (name, batch) in [("small", 64), ("wide", 16), ("weak", 2), ("fields", 8)] {
        cases.push(input(name, batch, [generated.join(format!("{name}.yu"))]));
    }
    for file in ["stats/stationarity", "stats/regression", "bioc/pcatools"] {
        cases.push(input(&format!("cold-{file}"), 1, [format!("examples/{file}.yu").into()]));
    }
    cases
}'''),
    ('if mode == "--check" {', 'if mode == "--check" || mode == "--public" {'),
    ('.check_at(text, Some(&file), false)', '.check_at(text, Some(&file), mode == "--public")'),
    ('        let start = Instant::now();', '''        let check = || {
        let lib = Prelude::standard().unwrap();
        let start = Instant::now();'''),
    ('lib.check_at(text.clone(), Some(file), false)', 'lib.check_at(text.clone(), Some(file), input.name == "weak")'),
    ('        (cpu() - begin, start.elapsed().as_nanos())', '''        (cpu() - begin, start.elapsed().as_nanos())
        };
        if input.name.starts_with("cold-") {
            std::thread::scope(|s| s.spawn(check).join().unwrap())
        } else { check() }'''),
]:
    assert probe.count(before) == 1, before
    probe = probe.replace(before, after)
(bench / "probe.rs").write_text(probe)
