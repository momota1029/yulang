"""Count assignment writes which survived optimization as actual calls."""
from pathlib import Path
import csv
import sys

d=Path(sys.argv[1])
writer=csv.writer(sys.stdout, lineterminator="\n")
writer.writerow("version case calls inclusive_Ir".split())
for version in ("before","after"):
    for case in ("math","paper"):
        lines=(d/f"calls-{version}-{case}/out.cg").read_text().splitlines()
        assert "events: Ir" in lines and any("::vm::Slot>::copy_scalar" in s for s in lines)
        calls=cost=0
        for i,line in enumerate(lines):
            if not line.startswith("cfn=<yu_core::recursive::branch::vm::select::Assignment>::write::"):
                continue
            assert lines[i+1].startswith("calls=")
            calls+=int(lines[i+1].split()[0][6:])
            cost+=int(lines[i+2].split()[1])
        writer.writerow([version,case,calls,cost])
