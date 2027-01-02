"""Only relink the probe. Take a first-check clock pass and then a second structural pass."""
from pathlib import Path
import sys
probe = Path(sys.argv[1]) / 'probe.rs'
s = probe.read_text()
s = s.replace('for pass in 0..=4 {', 'for pass in [1,0] {')
assert 'for pass in [1,0]' in s
probe.write_text(s)
