"""Enable public type checks on both passes of the fixed workload."""
from pathlib import Path

s = Path("notes/verification/2026-12-31-main-inference/probe.rs").read_text()
a = s.index('    if mode == "--check"')
b = s.index("    let measure =", a)
print(s[:a] + '''    if mode == "--check" {
        for pass in 0..2 {
            for case in &inputs {
                for (file, text) in &case.files {
                    for types in [false, true] {
                        let result = lib.check_at(text.clone(), Some(file), types).unwrap();
                        println!("{pass} {} {types} {result:?}", file.file_name().unwrap().to_str().unwrap());
                    }
                }
            }
        }
        return;
    }
''' + s[b:], end="")
