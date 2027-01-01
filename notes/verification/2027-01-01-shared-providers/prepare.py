"""Use the existing alternating pair driver, with two thread CPU milestones."""
from pathlib import Path
import shutil
import sys

out = Path(sys.argv[1])
notes = Path(__file__).resolve().parents[1]
src = (notes / "2026-12-31-main-inference/probe.rs").read_text()
shutil.copyfile(notes / "2026-12-31-propagation/compare.py", out / "compare.py")


def edit(old, new):
    global src
    assert src.count(old) == 1, old
    src = src.replace(old, new)


edit("    time::Instant,\n", "")
edit("    cases\n}", '''    cases.push(input(
        "shared32", 64, [generated.with_file_name("extra").join("shared32_001.yu")],
    ));
    cases
}''')
edit("        let start = Instant::now();", "        let mut entry = 0u128;")
edit('''                let report = lib.check_at(text.clone(), Some(file), false);
                drop(report.unwrap_or_else(|e| panic!("{file:?} {e:?}")));''', '''                let before = cpu();
                let mut boundary = None;
                lib.run_selected(text.clone(), Some(file), false, true, |_| {
                    boundary = Some(cpu());
                    Ok(vec![])
                }).unwrap_or_else(|e| panic!("{file:?} {e:?}"));
                entry += (boundary.unwrap() - before) as u128;''')
edit("start.elapsed().as_nanos()", "entry")
(out / "probe.rs").write_text(src.replace("wall", "entry"))
