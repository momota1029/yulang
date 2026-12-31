"""Linux x86-64. Inspect the entry of portable::run and the cold-run driver."""
from pathlib import Path
import re
from subprocess import check_output
import sys


def report(root, version):
    traces = root / ("trace-" + version)
    cases = sorted(p for p in traces.glob("*.ir"))
    assert len(cases) == 8
    profile = {p.stem: p.read_text() for p in cases}
    for kind in ("run", "run-cold"):
        exe = root / (kind + "-" + version)
        syms = check_output(["nm", "-SC", exe], text=True).splitlines()
        [portable] = [s.split() for s in syms if s.endswith("::machine::ssa::portable::run")]
        [machine] = [s.split() for s in syms if "::machine::Machine<false>>::run::<" in s]
        address = int(portable[0], 16)
        entry = check_output(["objdump", "-d", f"--start-address={address}",
                              f"--stop-address={address+48}", exe], text=True)
        space = int(re.search(r"sub\s+\$(0x[0-9a-f]+),%rsp", entry).group(1), 16)
        print(version, kind, hex(address), int(portable[1], 16), space,
              hex(int(machine[0], 16)), int(machine[1], 16), sep="\t")
    for label, suffix in [("portable", "::machine::ssa::portable::run"),
                          ("append", "::block::append::Append>::run")]:
        names = [k for k, s in profile.items() if any(
            x.startswith("fn=") and x.endswith(suffix) for x in s.splitlines())]
        print(version, label, ",".join(names) or "-", sep="\t")


print("version", "runner", "portable", "bytes", "stack_sub", "machine", "bytes", sep="\t")
for v in ("base", "jit"):
    report(Path(sys.argv[1]), v)
