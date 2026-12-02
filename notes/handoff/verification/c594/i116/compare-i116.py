"""Exact comparison of independently emitted Lean and Rust spans."""
from pathlib import Path
import re,sys
log,manifest=map(Path,sys.argv[1:])
expected={tuple(line.split('\t')) for line in manifest.read_text().splitlines()}
actual=set()
fixture=owner=kind=None
stats={}
for line in log.read_text().splitlines():
    if m:=re.match(r'fixtures/([^:]+): bytes=(\d+) recoveries=0 diagnostics=0 Missing/Error/Invalid=\[0, 0, 0\] lossless=true$',line):
        fixture=m[1]; stats[fixture]=int(m[2]); continue
    if m:=re.match(r'  (WhereClause|TypeDeclaration|BindingStatement) (\d+)\.\.(\d+) (.*?) owner=Some\(\(ImplDeclaration, (\d+)\)\)',line):
        sort,lo,hi,term,owner=m.groups()
        kind={'WhereClause':'where','TypeDeclaration':'output','BindingStatement':'method'}[sort]
        if kind in ('where','output'):
            actual.add((fixture,kind,owner,lo,hi))
        continue
    if line.startswith('  ') and not line.startswith('    '):
        owner=kind=None
    if owner is not None and kind is not None and (m:=re.match(r'    rhs (\d+)\.\.(\d+): ',line)):
        actual.add((fixture,kind+'-rhs',owner,m[1],m[2]))
assert len(stats)==3,stats
assert actual==expected,{'missing':sorted(expected-actual),'extra':sorted(actual-expected)}
assert sum('named-arg ' in line and line.endswith('true') for line in log.read_text().splitlines())==4
print(f"{len(expected)} exact owner/byte-span records across {len(stats)} fixtures, {sum(stats.values())} UTF-8 bytes of lossless Rust CST.")
