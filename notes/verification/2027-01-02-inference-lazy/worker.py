from pathlib import Path
p = Path("notes/verification/2026-12-31-main-inference/probe.rs")
s = p.read_text()
a = s.index("    let inputs = cases();")
b = s.index("    let measure =", a)
print(s[:a] + '''    let mut inputs = cases();
    let generated = PathBuf::from(env::var_os("YUAMI_WORKLOAD").unwrap());
    for name in ["read4", "whole4", "read32", "whole32", "read128", "whole128"] {
        inputs.push(input(name, 1, [generated.join(format!("{name}.yu"))]));
    }
    if mode == "--check" {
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
