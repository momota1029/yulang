"""Count calls to the native projection decoder from one Callgrind file."""
from pathlib import Path
import re
import sys


def count(path):
    lines = Path(path).read_text().splitlines()
    ids = {m.group(1) for line in lines if (m := re.fullmatch(
        r"c?fn=\((\d+)\) .*::machine::walk::native::(?:reader|memory)::project", line))}
    assert len(ids) == 1
    key = 'cfn=(' + ids.pop() + ')'
    calls = sum(int(lines[i+1].split()[0].split('=')[1])
                for i, line in enumerate(lines) if line.split(' ', 1)[0] == key)
    assert calls > 0
    return calls


if __name__ == '__main__':
    print(count(sys.argv[1]))
