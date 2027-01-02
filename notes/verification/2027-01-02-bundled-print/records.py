"""Locate the empty-key print records in the two local distribution builds."""
import csv
from hashlib import sha256
from pathlib import Path
import sys


def records(path):
    # The image begins with a 64-byte build identity and 32-byte fingerprint.
    with path.open("rb") as stream:
        stream.seek(96)

        def field():
            size = 0
            for shift in range(0, 64, 7):
                byte, = stream.read(1)
                size |= (byte & 127) << shift
                if byte < 128:
                    data = stream.read(size)
                    assert len(data) == size
                    return data
            raise ValueError("invalid field length")

        while stream.peek(1):
            key, payload = field(), field()
            if not key:
                yield payload


d = Path(sys.argv[1])
rows = csv.writer(sys.stdout, lineterminator="\n")
rows.writerow(["index", "before_bytes", "after_bytes", "before_sha256", "after_sha256"])
pairs = list(zip(records(d / "standard.headers"), records(d / "after.headers"), strict=True))
assert len(pairs) == 6
for index, (old, new) in enumerate(pairs):
    rows.writerow([index, len(old), len(new), sha256(old).hexdigest(), sha256(new).hexdigest()])
