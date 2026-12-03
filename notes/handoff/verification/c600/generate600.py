"""Project S3's expected typed declarations from the fixed C599 Rust CST archive.
No Lean AST, reducer, solver, lookup, or candidate is consumed here.
"""
import json
from pathlib import Path
import re
import sys

fixtures, table, lean_out, stats_out = map(Path, sys.argv[1:])
rows, parts = {}, {}
for line in table.read_text().split("\n"):
    a = line.split("\t")
    if a[0] == "ROW":
        _, f, n, tag, lo, hi, lo2, hi2, fields = a
        lo, hi, lo2, hi2 = map(int, (lo, hi, lo2, hi2))
        assert (lo, hi) == (lo2, hi2), a
        words = [bytes.fromhex(x).decode("utf-8") for x in fields.split(",")]
        rows.setdefault(f, []).append((int(n), tag, lo, hi, words))
    elif a[0] == "PART":
        _, f, n, owner, lo, hi, site, node, parent, x, y, s, e, token = a
        bucket = parts.setdefault((f, int(n)), {})
        assert site not in bucket
        bucket[site] = (int(s), int(e), token, owner, node, parent)

def key(i):
    return 16 + i

def label(s):
    n = 0
    for b in s.encode():
        n = 257 * n + b + 1
    return n

def lit(s):
    return json.dumps(s, ensure_ascii=False)

def ls(x):
    return "[" + ",".join(x) + "]"

def obj(*x):
    return "⟨" + ",".join(map(str,x)) + "⟩"

cases = []
summary = dict(files=0, bytes=0, decls=0, clauses=0, output_binders=0, where_eqs=0,
               impl_eqs=0, list_heads=0, nominal_heads=0, where_body_var=0)
assert set(rows) == {x.name for x in fixtures.glob("*.yu")}
for f, entries in sorted(rows.items()):
    raw = (fixtures/f).read_bytes()
    summary["files"] += 1
    summary["bytes"] += len(raw)
    assert [x[0] for x in entries] == list(range(len(entries)))
    enum = {w[0]:key(i) for i, tag, _, _, w in entries if tag == "enum"}
    roles = {w[0]:key(i) for i, tag, _, _, w in entries if tag == "role"}
    def piece(token, owner):
        return f"(.var {key(owner)+1})" if token.startswith("'") else f"(.app {enum[token]} [])"
    expected = []
    for i, tag, lo, hi, w in entries:
        if tag != "impl":
            continue
        info = parts.get((f,i), {})
        summary["decls"] += 1
        rid = roles[w[0]]
        hdr = raw[lo:hi].split(b"\n")[0].decode()
        assert hdr.startswith("impl " + w[0] + " ")
        right = hdr[len("impl " + w[0] + " "):].removesuffix(":")
        if right.startswith("(list '"):
            assert w[1] == "list" and right == "(list " + w[2] + ")", (f, right, w)
            head = f"(.app 1 [.var {key(i)}])"
            summary["list_heads"] += 1
        else:
            assert right == w[1]
            head = f"(.app {enum[right]} [])"
            summary["nominal_heads"] += 1
        cs, es, bs = [], [], []
        if "whereClause" in info:
            wc = info["whereClause"]
            we = info["whereRhs"]
            wn = info["whereArg"]
            tail = info["whereTail"]
            assert wc[3:] == ("implDecl","whereClause","indentedBlock")
            assert we[3:] == ("implDecl","typeExpression","typeNamedArgument")
            assert wc[0] <= tail[0] <= wn[0] <= we[0] < we[1] <= wn[1] <= tail[1] <= wc[1]
            for span in (wc,we,wn,tail):
                assert raw[span[0]:span[1]].decode()==span[2]
            match = re.fullmatch(r"where ('[^:]+): ([^ (]+)\(([^ =]+) = ([^)]*)\)", wc[2])
            assert match
            input_name, child_role, field, tok = match.groups()
            assert right == "(list " + input_name + ")"
            assert tok == we[2] and raw[we[0]-1:we[0]] == b" "
            e = obj(we[0], label(field), piece(tok,i))
            cs.append(obj(wc[0],roles[child_role],f"[.var {key(i)}]",ls([e])))
            if tok.startswith("'"):
                bs.append(obj(key(i)+1,wc[0],we[0]))
            summary["clauses"] += 1
            summary["where_eqs"] += 1
            summary["output_binders"] += len(bs)
        if "implField" in info:
            declaration = info["implField"]
            eq = info["implRhs"]
            assert eq[3:] == ("implDecl","typeExpression","typeDecl")
            assert raw[eq[0]:eq[1]].decode()==eq[2]
            match = re.fullmatch(r"type ([^ =]+) = (.*)", declaration[2])
            assert match and match[2] == eq[2]
            es.append(obj(eq[0], label(match[1]), piece(eq[2],i)))
            summary["impl_eqs"] += 1
            summary["where_body_var"] += int(eq[2].startswith("'"))
        d = obj(key(i),rid,ls([head]),ls(cs),ls(es),ls(bs))
        expected.append(obj(i,len(expected),obj(lo,hi),d))
    cases.append((f,lit(raw.decode("utf-8")),ls(expected)))
header = """import Yulang.GeneralDeclarativeI65I74SurfaceA2S3S2Link600

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3.Corpus600
open S3
structure Case where
  name : String
  original : String
  expected : List TypedRow

"""
data = "\n".join(f"def entry{i} : Case := ⟨{lit(f)},{src},{rows}⟩" for i,(f,src,rows) in enumerate(cases))
roster = "\n\ndef cases : List Case := [" + ",".join(f"entry{i}" for i in range(len(cases))) + "]\n"
lean_out.write_text(header+data+roster+"\nend Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3.Corpus600\n")
stats_out.write_text(json.dumps(summary, indent=2, sort_keys=True)+"\n")
print(json.dumps(summary,sort_keys=True))
