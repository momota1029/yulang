"""The standard 43-file harness with trace boundaries outside each check."""
from pathlib import Path
import subprocess
import sys

worker = Path('notes/verification/2027-01-02-inference-program/worker.py')
s = subprocess.check_output([sys.executable, '-B', worker], text=True)
assert s.count('// CLEAR') == s.count('// REPORT') == 1
focus = '''    if mode == "--focus" {
        for (i, f) in env::args().skip(2).enumerate() {
            let path = Path::new(&f);
            let text: Arc<str> = fs::read_to_string(path).unwrap().into();
            eprintln!("case 0 {i}");
            let result = lib.check_at(text, Some(path), false);
            eprintln!("done");
            println!("{} {result:?}", path.file_name().unwrap().to_str().unwrap());
        }
        return;
    }
'''
anchor = '    if mode == "--report" {'
assert s.count(anchor) == 1
print(s.replace('// CLEAR','eprintln!("case {pass} {i}");')
       .replace('// REPORT','eprintln!("done");').replace(anchor,focus+anchor), end='')
