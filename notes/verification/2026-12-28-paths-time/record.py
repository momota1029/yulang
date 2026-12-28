"""Convert measured JSON lines into lossless CSV. Check run order on both paths."""
import csv
import json
from pathlib import Path
import sys

from measure import schedule


def check(name, rows):
    for i, (plan, row) in enumerate(zip(schedule(name), rows, strict=True), 1):
        assert row['seq'] == i
        assert all(row[k] == v for k, v in plan.items())
        assert row['wall_ns'] > row['compile_ns'] > 0
        if row['kind'] != 'pdf':
            assert row['core0'] == row['core1'] == 8
    return rows


def read(directory, name):
    def field(k, v):
        return v if k in ('version', 'label', 'setting', 'kind') else int(v)

    with (directory / (name + '.csv')).open() as f:
        rows = [{k: field(k, v) for k, v in row.items() if v} for row in csv.DictReader(f)]
    return check(name, rows)


if __name__ == '__main__':
    directory = Path(sys.argv[1])
    for name in sys.argv[2:]:
        lines = (directory / (name + '.jsonl')).read_text().splitlines()
        rows = check(name, list(map(json.loads, lines)))
        keys = dict.fromkeys(k for row in rows for k in row)
        with (directory / (name + '.csv')).open('x', newline='') as f:
            writer = csv.DictWriter(f, fieldnames=keys, lineterminator='\n')
            writer.writeheader()
            writer.writerows(rows)
        assert read(directory, name) == rows
