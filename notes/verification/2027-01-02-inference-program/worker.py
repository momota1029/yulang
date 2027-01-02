"""Extend the existing differential worker with two ordered whole-corpus passes."""
from pathlib import Path
import subprocess
import sys

worker = Path("notes/verification/2027-01-02-inference-supply/worker.py")
code = subprocess.check_output([sys.executable, "-B", worker], text=True)
anchor = '    if mode == "--check" {'
assert code.count(anchor) == 1
driver = '''    if mode == "--sample" {
        for pass in 1..=2 {
            let mut i = 0;
            for case in &inputs {
                for (file, text) in &case.files {
                    // CLEAR
                    let start = Instant::now();
                    let before = cpu();
                    drop(lib.check_at(text.clone(), Some(file), false).unwrap());
                    let cost = cpu() - before;
                    let wall = start.elapsed().as_nanos();
                    println!("CASE {pass} {i} {cost} {wall}");
                    // REPORT
                    i += 1;
                }
            }
            assert_eq!(i, 43);
        }
        return;
    }
'''
if '--trace' in sys.argv:
    driver = driver.replace('// CLEAR','yu_core::template_clock::clear();')
    driver = driver.replace('// REPORT','yu_core::template_clock::report();')
print(code.replace(anchor, driver + anchor), end='')
