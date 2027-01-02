"""Keep check_at boundaries and input order identical to the earlier study."""
from pathlib import Path
import subprocess
import sys

prior = Path("notes/verification/2027-01-02-inference-arrival/worker.py")
code = subprocess.check_output([sys.executable, "-B", prior], text=True)
if "--instrument" in sys.argv:
    entry = '    let mode = env::args().nth(1).unwrap_or_default();'
    assert code.count(entry) == 1 and code.count('eprintln!("done");') == 2
    code = code.replace(entry, entry + '''
    let detail = env::var_os("YU_READY_DETAIL").is_some();
    yu_core::ready_probe::begin(detail);''')
    for case in ('eprintln!("case {pass} {i}");', 'eprintln!("case 0 {i}");'):
        assert code.count(case) == 1
        code = code.replace(case, case + ' yu_core::ready_probe::begin(detail);')
    code = code.replace('eprintln!("done");', 'yu_core::ready_probe::finish(); eprintln!("done");')
print(code, end="")
