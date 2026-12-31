"""Print median and range after discarding pass 0 for each case."""
import csv
from pathlib import Path
from statistics import median

print("mode case arm count run_us low_us high_us read_us total_us vs_remote vs_page")
for worker in ("main","new"):
    files = sorted(Path().glob(worker+"-*.csv"))
    assert len(files) == 2
    groups = {}
    for file in files:
        rows = list(csv.DictReader(file.open()))
        assert len(rows) == 260
        for row in rows:
            if int(row["pass"]):
                groups.setdefault((row["case"],row["arm"]), []).append(row)
    assert len(groups)==20
    for case in ("tiny","init","shared","offset","resume"):
        def times(arm, key="run_ns"):
            values = [int(r[key]) for r in groups[case,arm]]
            assert len(values) == 24
            return values
        for arm in ("none","remote","page","trace"):
            run, read = times(arm), times(arm,"read_ns")
            print(worker,case,arm,len(run),
                  *(round(x/1000,3) for x in (median(run),min(run),max(run),
                      median(read),median(x+y for x,y in zip(run, read)))),
                  *(sum(x<y for x,y in zip(run,times(k))) for k in ("remote","page")))
