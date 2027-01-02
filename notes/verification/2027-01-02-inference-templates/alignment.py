"""Check the entire nesting before importing a fresh sample for each visit."""
from events import times
import csv
import sys

with open(sys.argv[1]) as f:
    reused = times(f)
with open(sys.argv[2]) as f:
    fresh = times(f)
report = csv.writer(sys.stdout, lineterminator='\n')
report.writerow('pass case scopes expressions solves reused_scopes reused_expr reused_solves'.split())
assert list(reused) == list(fresh) == [(p,i) for p in (1,2) for i in range(43)]
for key, runs in fresh.items():
    ref = reused[key]
    def shape(run):
        return [(t,s) for t,s,_ in run]
    def counts(r):
        return len(r), sum(t=='E' for t,*_ in r), sum(t=='S' for t,*_ in r)
    assert len(runs) == len(ref) == 4
    assert all(shape(x) == shape(ref[0]) for x in runs), key
    assert all(shape(x) == shape(ref[1]) for x in ref[1:]), key
    report.writerow([*key,*counts(ref[0]),*counts(ref[1])])
