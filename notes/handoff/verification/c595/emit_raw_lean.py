"""Preserve raw ranges recorded independently by parse_file, in receipt order."""
from pathlib import Path
from collections import defaultdict
import sys

keys = ["Seed","Stone","Closed","Mismatch","Keep","Inspect","Rival","Spare","SpareNominal","SpareList","Unicode","Duplicate"]
origins = [line.split("\t") for line in Path(sys.argv[1]).read_text().splitlines()]
raw = {}
for line in Path(sys.argv[2]).read_text().splitlines():
    if line.startswith("RAW\t"):
        _,f,i,s,a,b = line.split("\t")
        assert (f,i,s) not in raw
        assert all(x.isascii() and x.isdecimal() for x in [a,b])
        raw[f,i,s] = a,b
mapping = defaultdict(list)
for row in origins:
    f,i,s = row[0],row[1],row[5]
    mapping[f].append(raw.pop((f,i,s)))
assert not raw and len(mapping)==len(keys)
out = ["""import Yulang.GeneralDeclarativeI65I74SurfaceA2S1Raw595
import Yulang.GeneralDeclarativeI65I74SurfaceA2S1Cst595

/-! Raw pre-trim ranges from the same actual parser run. This finite
proof uses no native evaluator and does not assert a general Rust
trivia contract. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.RawCst

open SurfaceA2Goal594 (File)
open SurfaceA1Goal570 (Span)
open Cst
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
"""]
for k,(nm,rs) in zip(keys,mapping.items(), strict=True):
    assert nm.endswith(".yu")
    out.append(f"def raw{k} : List Span := ["+", ".join(f"⟨{a},{b}⟩" for a,b in rs)+"]")
    out.append(f"theorem rust_raw_{k}_exact : raw{k} = rust{k}.map rawSpanFor := by decide\n")
out.append("def rawFixtures : List (((String × File) × List Mark) × List Span) :=\n  ["+
           ",\n   ".join(f"(cstFixtures[{i}],raw{k})" for i,k in enumerate(keys))+"]\n")
out.append("""theorem raw_table_is_complete
    {e : ((String × File) × List Mark) × List Span} (h : e ∈ rawFixtures) :
    e.1 ∈ cstFixtures ∧ e.2 = e.1.2.map rawSpanFor := by
  simp only [rawFixtures,List.mem_cons,List.not_mem_nil,or_false] at h""")
out.append("  rcases h with "+" | ".join(["h"]*12))
out.append("  all_goals subst e")
for i,k in enumerate(keys):
    out.append(f"  · exact ⟨List.getElem_mem _,rust_raw_{k}_exact⟩")
out.append("""
/-- The independently recorded raw range at the given Rust tape index
reads the right authored bytes, including the single canonical space
at a named where RHS. -/
theorem rust_raw_entry_reads_original_bytes
    {e : ((String × File) × List Mark) × List Span} {m : Mark} {i : Nat}
    (h : e ∈ rawFixtures) (row : e.1.2[i]? = some m) :
    e.2[i]? = some (rawSpanFor m) ∧
      readBytes e.1.1.2.text (rawSpanFor m) = (rawSpelling m).toByteArray := by
  obtain ⟨inputs,same⟩ := raw_table_is_complete h
  have cert := rust_cst_certifies_original_file inputs (List.mem_of_getElem? row)
  have canonical := Actual.fixture_keeps_syntax_scope (cst_fixture_is_complete inputs).2
  exact ⟨by rw [same,List.getElem?_map,row]; rfl,source_origin_raw_bytes canonical cert.1⟩

theorem unicode_raw_range_keeps_one_space_not_zero_or_two :
    checkCstPair Actual.withUnicode Actual.unicodeRhs ⟨317,320⟩ = true ∧
    checkCstPair Actual.withUnicode Actual.unicodeRhs ⟨318,320⟩ = false ∧
    checkCstPair Actual.withUnicode Actual.unicodeRhs ⟨316,320⟩ = false := by
  have h := (emit_origins_membership_iff Actual.withUnicode Actual.unicodeRhs).mp (by decide)
  have p := (check_origin_iff_source_when_scoped Actual.unicode_control_scoped).mpr h
  simp only [checkCstPair,p,Bool.true_and]
  decide

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.RawCst
""")
Path(sys.argv[3]).write_text("\n".join(out))
