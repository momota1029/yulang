"""Compare symbol boundaries in the two builds. Inclusive costs can overlap."""
from collections import Counter
from pathlib import Path
import csv
import sys

vm = "yu_core::recursive::branch::vm::"
symbols = {
    "<yu_core::recursive::branch::Program>::validate_steps": "validate",
    "<yu_core::recursive::branch::image::bodies::BodyTable>::get": "body_lookup",
    "<" + vm + "choices::Choices>::transfer": "transfer",
    "<" + vm + "select::Assignment>::execute": "assignment",
    "<" + vm + "Machine>::direct": "direct",
    "<" + vm + "select::chain::Chain>::follow": "follow_chain",
    "<" + vm + "choices::Choices>::before_write": "before_write",
    "<" + vm + "choices::Choices>::destination": "destination",
    "core::ptr::drop_glue::<" + vm + "Slot>": "drop_slot",
    "core::ptr::drop_glue::<yu_core::recursive::branch::Value>": "drop_value",
    vm + "select::decode": "decode",
    "<yu_core::recursive::branch::Program>::group_selections": "group_selections",
    "<" + vm + "word::Word>::fast": "fast",
    "<" + vm + "select::chain::Chain>::execute": "execute_chain",
    "<" + vm + "select::chain::Chain>::prepare": "prepare_chain",
}


def group(name):
    if name.startswith(("<yu_core::recursive::branch::Program>::run_session::<",
                        "<yu_core::effect::nominal::syntax::script::Script>::execute_with_roots::")):
        return "loop"
    return symbols.get(name, symbols.get(name.split("::<", 1)[0], "rest"))


d = Path(sys.argv[1])
writer = csv.writer(sys.stdout, lineterminator="\n")
writer.writerow("version case symbol self_Ir calls inclusive_Ir".split())
for version in ("before", "after"):
    for case in ("math", "paper"):
        own, calls, work = Counter(), Counter(), Counter()
        data = (d / f"cg-{version}-{case}/out.cg").read_text().splitlines()
        for line in data:
            if line.startswith("fn="):
                caller = group(line[3:])
            elif line and line[0].isdigit():
                own[caller] += int(line.split()[1])
        total, = (int(row.split()[1]) for row in data if row.startswith("summary:"))
        assert own.total() == total

        data = (d / f"calls-{version}-{case}/out.cg").read_text().splitlines()
        assert "events: Ir" in data
        for i, line in enumerate(data):
            if line.startswith("cfn=") and (key := group(line[4:])) != "rest":
                assert data[i+1].startswith("calls=")
                calls[key] += int(data[i+1].split()[0][6:])
                work[key] += int(data[i+2].split()[1])
        assert own["loop"] and calls["loop"]
        for key in ("loop", *symbols.values(), "rest"):
            writer.writerow([version, case, key, own[key],
                             calls[key] if key != "rest" else "",
                             work[key] if key != "rest" else ""])
