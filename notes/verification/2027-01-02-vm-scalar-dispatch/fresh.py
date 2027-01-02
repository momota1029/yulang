"""Use a fresh checked script for each pair, then execute it twice."""
from pathlib import Path
import sys

base = Path(sys.argv[1]) / "notes/verification/2027-01-01-vm-literals"
s = (base / "worker.rs").read_text()
assert "for_print()" in s
i = s.index("    let input =")
j = s.index('            println!("ready')
k = s.index("                let mut digest")
m = s.index("                    let mut out")
n = s.index('            }\n            Ok(Vec::new())')
source = s[:i] + '''    assert!(print);
    println!("ready writer");
    for line in io::stdin().lock().lines() {
        assert_eq!(line.unwrap(), "2");
''' + s[i:j] + '''            assert_eq!(kind, "writer");
            for _ in 0..2 {
''' + s[k:m].replace("                for _ in 0..count {\n", "") + s[m:n].replace(
    '                }\n                println!', '                println!'
) + s[n:].replace(".unwrap();\n}", ".unwrap();\n    }\n}")
assert "count" not in source
(base / "twice.rs").write_text(source)
(base / "twice.sh").write_text((base / "link.sh").read_text().replace("worker.rs", "twice.rs"))
