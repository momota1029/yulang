"""Use every permutation of three versions in the prepared VM comparison.
Rotate the three versions over the three measured CLI trials.
Only change a disposable copy of the previous harness.
"""
from pathlib import Path
import sys


def patch(name, old, new):
    path = Path(sys.argv[1]) / name
    text = path.read_text()
    assert text.count(old) == 1
    path.write_text(text.replace(old, new))


patch("bench.py", "            if len(order) == 4:", """            if len(order) == 3:
                from itertools import permutations
                order = list(permutations(order))[trial % 6]
            elif len(order) == 4:""")
patch("cli.py", "        if restart:", "        if restart or len(versions) == 3:")
