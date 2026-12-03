"""Build cross-file expected acceptance from independently generated rows.
Table bytes are the new Python oracle's structural Lean literals; fixture
bytes are the exact prior Rust corpus. Compare whole rows, not file digests.
"""
import json
from pathlib import Path
import re
import sys

case_lean, neg_dir, generated, stats = map(Path, sys.argv[1:])
cases = []
for line in case_lean.read_text().split("\n"):
    m = re.fullmatch(r'def entry(\d+) : Case := ⟨("(?:[^"\\]|\\.)*"),("(?:[^"\\]|\\.)*"),(\[.*\])⟩', line)
    if not m:
        continue
    i, name, original, rows = m.groups()
    assert int(i) == len(cases)
    cases.append((json.loads(name),json.loads(original),rows))
assert len(cases) == 41
matrix = [[x[2]==y[2] for y in cases] for x in cases]
diagonal = sum(matrix[i][i] for i in range(len(cases)))
cross = sum(sum(a) for a in matrix)-diagonal
different = [(x[0],y[0]) for i,x in enumerate(cases) for j,y in enumerate(cases)
             if matrix[i][j] and x[1]!=y[1]]
assert len(different)<=cross
neg = [(p.name,p.read_text()) for p in sorted(neg_dir.glob("*.yu"))]
assert len(neg)==3
d= "["+",\n ".join("["+",".join(str(v).lower() for v in row)+"]" for row in matrix)+"]"
n="["+",\n ".join("("+json.dumps(name)+","+json.dumps(txt,ensure_ascii=False)+")" for name,txt in neg)+"]"
generated.write_text("import Yulang.GeneralDeclarativeI65I74SurfaceA2S3Corpus600\n\n"
    "namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3.Corpus600\n"
    "def matrix : List (List Bool) := "+d+"\n"
    "def negativeTexts : List (String × String) := "+n+"\n"
    "end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3.Corpus600\n")
summary=dict(pairs=len(cases)**2,accepted=diagonal+cross,rejected=len(cases)**2-diagonal-cross,
             equal_table_different_bytes=different)
stats.write_text(json.dumps(summary,ensure_ascii=False,indent=2)+"\n")
print({k:(len(v) if isinstance(v,list) else v) for k,v in summary.items()})
