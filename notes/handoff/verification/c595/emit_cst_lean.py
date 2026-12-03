"""Convert actual Rust-observed rows into audit data; no Lean output read."""
import csv
import json
import sys
from collections import defaultdict
from pathlib import Path

items = [
 ("seed-capture.yu","Seed","SurfaceA2Goal594.Actual.positive"),
 ("stone-release.yu","Stone","SurfaceA2Goal594.Actual.releaseStone"),
 ("closed-match.yu","Closed","SurfaceA2Goal594.Actual.checkRose"),
 ("same-head-mismatch.yu","Mismatch","SurfaceA2Goal594.Actual.wrongAzure"),
 ("keep-rec.yu","Keep","SurfaceA2Goal594.Actual.keepsRec"),
 ("inspect-rec.yu","Inspect","SurfaceA2Goal594.Actual.inspectsRec"),
 ("ambiguous-output.yu","Rival","SurfaceA2Goal594.Actual.ambiguous"),
 ("spare-no-impl.yu","Spare","SurfaceA2Goal594.I116.Examples.noImpl"),
 ("spare-wrong-head.yu","SpareNominal","SurfaceA2Goal594.I116.Examples.wrongHead"),
 ("spare-right-head.yu","SpareList","SurfaceA2Goal594.I116.Examples.rightHead"),
 ("unicode-before-owner.yu","Unicode","Actual.withUnicode"),
 ("duplicate-parent.yu","Duplicate","Actual.duplicateParent"),
]
owner = {"roleDecl","implDecl"}
site = {"roleField","whereClause","whereTail","whereArg","whereRhs","implField","implRhs"}
node = {"typeDecl","statement","whereClause","indentedBlock","typeCallTail","typeExpression","typeNamedArgument"}
out = ["""import Yulang.GeneralDeclarativeI65I74SurfaceA2S1Actual595

/-! Generated Rust CST observations. Regenerate from the independent parser TSV.
The proof compares the entire ordered list in Lean, not only its length
or a set of tokens. This is finite evidence, not parser-correctness in general. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Cst

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
open SurfaceA2Goal594 (File)
"""]
groups = defaultdict(list)
with Path(sys.argv[1]).open() as f:
    for row in csv.reader(f,delimiter="\t",quoting=csv.QUOTE_NONE):
        fname,i,o,oa,ob,siteTag,n,p,pa,pb,sa,sb,tok = row
        assert fname in {x[0] for x in items}
        assert o in owner and siteTag in site and n in node and p in node
        assert all(v.isascii() and v.isdecimal() for v in [i,oa,ob,pa,pb,sa,sb])
        assert tok.isascii() and all(32 <= ord(c) < 127 for c in tok)
        groups[fname].append(f"  ⟨{i},.{o},⟨{oa},{ob}⟩,.{siteTag},.{n},.{p},⟨{pa},{pb}⟩,⟨{sa},{sb}⟩,{json.dumps(tok)}⟩")
assert len(groups)==len(items)
for fname,key,where in items:
    out.append(f"def rust{key} : List Mark := [\n"+",\n".join(groups[fname])+"\n]\n")
    out.append(f"theorem rust_{key}_exact : rust{key} = emitOrigins {where} := by decide\n")
out.append("def cstFixtures : List ((String × File) × List Mark) := [\n"+
           ",\n".join(f'  (({json.dumps(fname)},{loc}),rust{key})' for fname,key,loc in items)+"\n]\n")
out.append("""theorem cst_fixture_is_complete {e : (String × File) × List Mark} (h : e ∈ cstFixtures) :
    e.2 = emitOrigins e.1.2 ∧ e.1 ∈ Actual.fixtures := by
  simp only [cstFixtures,List.mem_cons,List.not_mem_nil,or_false] at h""")
out.append("  rcases h with "+" | ".join(["h"]*12))
out.append("  all_goals subst e")
for fname,key,_ in items:
    out.append(f"  · exact ⟨rust_{key}_exact,by simp [Actual.fixtures]⟩")
out.append("""
theorem rust_cst_certifies_original_file {e : (String × File) × List Mark} {m : Mark}
    (input : e ∈ cstFixtures) (entry : m ∈ e.2) : ExactOrigin e.1.2 m := by
  obtain ⟨same,fixture⟩ := cst_fixture_is_complete input
  exact Actual.every_emitted_fixture_origin_is_exact fixture (same ▸ entry)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Cst
""")
Path(sys.argv[2]).write_text("\n".join(out))
