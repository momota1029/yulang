"""Locate the three Step tests in these x86-64 builds. No fixed addresses."""
from collections import Counter
import csv
import os
from pathlib import Path
import re
from subprocess import check_output
import sys

os.environ["DEBUGINFOD_URLS"] = ""
root = Path(sys.argv[1])


def locate(exe):
    # The loop may be inlined into the Script callback.
    names = check_output(["nm", "-n", "-S", "-C", exe], text=True)
    for row in names.splitlines():
        if ">::run_with_print_inputs<std::io::stdio::StdoutLock," not in row:
            continue
        address, size, _, name = row.split(maxsplit=3)
        if not name.startswith(("<yu_core::recursive::branch::Program>::run_session::<false,",
                                "<yu_core::effect::nominal::syntax::script::Script>::execute_with_roots::")):
            continue
        start = int(address, 16)
        asm = check_output(["objdump", "-d", "--no-show-raw-insn", f"--start-address={start}",
                            f"--stop-address={start+int(size, 16)}", exe], text=True)
        code = []
        for line in asm.splitlines():
            match = re.fullmatch(r"\s*([0-9a-f]+):\s+(.*)", line)
            if match:
                code.append((int(match[1], 16), match[2].split()))
        for i, (_, op) in enumerate(code):
            if op[:1] != ["movzbl"]:
                continue
            span = code[i:i+8]
            if [x[0] for _, x in span] != ["movzbl", "cmp", "je", "cmp", "je", "cmp", "jne", "mov"]:
                continue
            if [span[j][1][1] for j in [1, 3, 5]] == ["$0x8,%eax", "$0x9,%eax", "$0xd,%eax"]:
                yield name, start, [pc for pc, _ in span]


def samples(version, case, name):
    counts = Counter()
    total = 0
    for trial in range(6):
        path = root / f"paired-{version}-{case}-{trial}" / "perf.data"
        out = check_output(["perf", "script", "--no-inline", "-G", "-F", "time,ip,sym,symoff,dso",
                            "-i", path], text=True)
        for line in out.splitlines():
            total += 1
            symbol = line.split(maxsplit=2)[2]
            if symbol.startswith(name + "+0x"):
                counts[int(symbol[len(name)+1:].split()[0], 16)] += 1
    return total, counts


writer = csv.writer(sys.stdout, lineterminator="\n")
writer.writerow("version case op test_offset tested matched Bcm total_Bcm perf_cmp perf_jump perf_total".split())
for version in ("before", "after"):
    (name, start, pcs), = locate(root / version)
    for case in ("paper", "math"):
        lines = (root / f"dispatch-{version}-{case}" / "out.cg").read_text().splitlines()
        assert "events: Ir Bc Bcm Bi Bim" in lines and "positions: instr line" in lines
        summary, = [line.split() for line in lines if line.startswith("totals:")]
        stats = {}
        for line in lines:
            if line.startswith("0x"):
                pc, _, *values = line.split()
                if int(pc, 16) in pcs:
                    assert int(pc, 16) not in stats
                    stats[int(pc, 16)] = [int(x) for x in values] + [0]*4
        total, counts = samples(version, case, name)
        assert stats[pcs[0]][0] == stats[pcs[1]][0] and counts
        for i, op in zip((1, 3, 5), ("Assign", "Binary", "Unless"), strict=True):
            cmp, jump, following = pcs[i:i+3]
            tested, branches, missed = stats[jump][:3]
            assert tested == branches == stats[cmp][0]
            # Only the last equality takes the fall-through path.
            fallthrough = stats[following][0]
            hits = fallthrough if op == "Unless" else tested - fallthrough
            writer.writerow([version, case, op, hex(cmp-start), tested, hits, missed, summary[3],
                             counts[cmp-start], counts[jump-start], total])
