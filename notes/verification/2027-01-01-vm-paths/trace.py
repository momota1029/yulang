"""Count instructions inside VM execution, including calls beyond dispatch."""
from pathlib import Path
import sys

target = None
lines = set()
loop = set()
together = set()
total = own = dispatch = helpers = 0
child = False
for row in Path(sys.argv[1]).open():
    if row.startswith("events:"):
        events = row.split()[1:]
    if row.startswith("summary:"):
        counters = dict(zip(events, map(int, row.split()[1:])))
        total = int(row.split()[1])
    elif row.startswith("ob="):
        executable = row.rstrip().endswith("/run-base")
    elif row.startswith("fn="):
        method = row.split("::machine::Machine<false>>::")[-1]
        target = method.split("::")[0].strip()
        child = False
    elif row.startswith("calls="):
        child = True
    elif row.startswith("0x"):
        if executable and not child:
            pc, _, count = row.split()[:3]
            if int(count):
                block = int(pc, 16) // 64
                lines.add(block)
                own += int(count)
                if target == "run":
                    dispatch += int(count)
                    loop.add(block)
                    together.add(block)
                elif target in sys.argv[2:]:
                    helpers += int(count)
                    together.add(block)
        child = False
assert total >= own >= dispatch + helpers and own > 0
print(total, own, dispatch, helpers, len(lines), len(loop), len(together), counters["I1mr"], counters["Bcm"], counters.get("Bim", 0), sep="\t")
