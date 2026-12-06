#!/usr/bin/env python3
"""Synthetic wire-format checks only. No native output and no fixture claim."""
import copy
import runpy
from pathlib import Path

C = runpy.run_path(str(Path(__file__).with_name("check-native-snapshot.py")))
validate = C["validate_section"]
raw = b"my answer = (a).f (b)\n"
hi = len(raw) - 1
s = C["raw_extents"](raw, 0, hi)
triple = f"Some([{s[0]}..{s[1]}, {s[2]}..{s[3]}, {s[4]}..{s[5]}])"
owner = ["ROOT","0","BindingStatement","0",str(hi),"true"]
base = [
    ["BEGIN","synthetic",str(len(raw)),"0",str(hi)], ["ROOT-COUNT","1"], owner,
    ["SHAPE","Some(0)",triple,"1"], ["RECOVERY-COUNT","0"],
    ["CONDITIONS","true","true"], ["END","synthetic"],
]
assert validate(base,raw,True) == ("synthetic","matches")
print("PASS synthetic selected owner and complete empty projection")
unknown = base[:4] + [["UNKNOWN","StructuralInvariant"],base[-1]]
assert validate(unknown,raw,True) == ("synthetic","unknown")
print("PASS synthetic projection failure remains unknown")
edge = base[:4] + [
    ["RECOVERY-COUNT","1"],
    ["RECOVERY","0","7","Missing",str(hi),str(hi),"None","true","[Root]"],
    ["CONDITIONS","true","false"],base[-1],
]
assert validate(edge,raw,True) == ("synthetic","counterexample")
print("PASS synthetic zero-width end recovery is a contrary observation")

def reject(label,rows):
    try:
        validate(rows,raw,True)
    except (ValueError,StopIteration):
        print("PASS synthetic " + label)
    else:
        raise AssertionError(label)

omitted = copy.deepcopy(edge)
omitted.pop(5)
reject("missing recovery record does not become empty", omitted)
shift = copy.deepcopy(base)
shift[3][1] = "Some(1)"
reject("forged owner ordinal is not the marked root", shift)
shift = copy.deepcopy(base)
shift[3][2] = triple.replace(str(s[0])+"..",str(s[0]+1)+"..",1)
reject("retimed receiver extent is rejected", shift)
shift = copy.deepcopy(base)
shift[1][1] = "2"
reject("omitted direct-root record cannot pass count", shift)
bad = copy.deepcopy(edge)
bad[5][6] = "false"
reject("wrong endpoint classification is rejected", bad)
