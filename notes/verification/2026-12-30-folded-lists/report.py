"""Validate the external runs and retain both wall and process times."""
from pathlib import Path
import csv
import json
import sys

out = Path(sys.argv[2])
with (out/"runs.csv").open("w") as raw, (out/"summary.csv").open("w") as table:
    runs = csv.writer(raw, lineterminator="\n")
    times = csv.writer(table, lineterminator="\n")
    fields = ("case","name","sample","ns","cpu_ns")
    runs.writerow(["suite", *fields])
    count = 0
    for suite in ("prefix", "series"):
        root = Path(sys.argv[1])/suite/(sys.argv[3] if len(sys.argv)>3 else "paired")
        meta = json.loads((root/"environment.json").read_text())
        assert not meta["problems"], meta["problems"]
        with (root/"summary.csv").open() as f:
            data = csv.reader(f)
            header = next(data)
            if not count:
                times.writerow(["suite", *header])
            rows = list(data)
            times.writerows([[suite,*row] for row in rows])
        answers = {}
        for line in (root/"raw.jsonl").read_text().splitlines():
            trial = json.loads(line)
            assert trial["passed"] and trial["ns"] > 0, trial
            if trial["name"] in ("Yuami", "OtherYuami"):
                key = trial["case"]
                assert answers.setdefault(key, trial["answer"]) == trial["answer"]
            runs.writerow([suite, *(trial[k] for k in fields)])
            count += 1
        assert {r[0] for r in rows} == set(answers)
    print(count)
