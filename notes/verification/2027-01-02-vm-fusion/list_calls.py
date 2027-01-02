"""Count non-inlined list operations. Inclusive instruction counts can overlap."""
from collections import Counter
from pathlib import Path
import csv
import sys

d = Path(sys.argv[1])
vm = "<yu_core::recursive::branch::vm::"
names = {
    vm + "lists::Instruction>::execute": "execute",
    vm + "lists::Instruction>::read_into": "read_into",
    vm + "lists::List as core::ops::drop::Drop>::drop": "drop_list",
    vm + "choices::Choices>::transfer": "transfer",
    vm + "Slot>::copy_scalar": "copy_scalar",
}
writer = csv.writer(sys.stdout, lineterminator="\n")
writer.writerow("version case function calls inclusive_Ir".split())
for version in sys.argv[2:]:
    for case in ("math","paper"):
        calls, counts = Counter(), Counter()
        lines = (d/f"calls-{version}-{case}/out.cg").read_text().splitlines()
        assert "events: Ir" in lines
        for i, line in enumerate(lines):
            if line.startswith("cfn=") and (name := names.get(line[4:])):
                assert lines[i+1].startswith("calls=")
                calls[name] += int(lines[i+1].split()[0][6:])
                counts[name] += int(lines[i+2].split()[1])
        assert calls["execute"]
        for name in names.values():
            writer.writerow([version,case,name,calls[name],counts[name]])
