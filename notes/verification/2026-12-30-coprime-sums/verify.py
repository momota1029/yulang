"""Check all exact fractions in the register/script comparison table."""
import json
import sys
from pathlib import Path

root = Path(sys.argv[1])
for name in sys.argv[2:]:
    rows = Path(name).read_text().splitlines()[1:]
    parts = 0
    assert len(rows) == len(list(root.glob("*.out")))
    for line in rows:
        key, *_, value = line.split("\t")
        expected = (root/(key+".out")).read_text()
        assert json.loads(value) == expected, key
        parts += len(expected.splitlines())
    print(len(rows), parts)
