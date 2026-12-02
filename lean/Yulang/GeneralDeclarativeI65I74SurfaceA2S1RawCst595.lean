import Yulang.GeneralDeclarativeI65I74SurfaceA2S1Raw595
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

def rawSeed : List Span := [⟨97,105⟩, ⟨155,170⟩, ⟨166,170⟩, ⟨221,237⟩, ⟨232,237⟩, ⟨293,318⟩, ⟨308,318⟩, ⟨309,317⟩, ⟨314,317⟩, ⟨323,336⟩, ⟨334,336⟩]
theorem rust_raw_Seed_exact : rawSeed = rustSeed.map rawSpanFor := by decide

def rawStone : List Span := [⟨97,105⟩, ⟨155,170⟩, ⟨166,170⟩, ⟨221,237⟩, ⟨232,237⟩, ⟨293,318⟩, ⟨308,318⟩, ⟨309,317⟩, ⟨314,317⟩, ⟨323,336⟩, ⟨334,336⟩]
theorem rust_raw_Stone_exact : rawStone = rustStone.map rawSpanFor := by decide

def rawClosed : List Span := [⟨97,105⟩, ⟨155,170⟩, ⟨166,170⟩, ⟨221,237⟩, ⟨232,237⟩, ⟨293,320⟩, ⟨308,320⟩, ⟨309,319⟩, ⟨314,319⟩, ⟨325,340⟩, ⟨336,340⟩]
theorem rust_raw_Closed_exact : rawClosed = rustClosed.map rawSpanFor := by decide

def rawMismatch : List Span := [⟨97,105⟩, ⟨155,170⟩, ⟨166,170⟩, ⟨221,237⟩, ⟨232,237⟩, ⟨293,321⟩, ⟨308,321⟩, ⟨309,320⟩, ⟨314,320⟩, ⟨326,341⟩, ⟨337,341⟩]
theorem rust_raw_Mismatch_exact : rawMismatch = rustMismatch.map rawSpanFor := by decide

def rawKeep : List Span := [⟨97,105⟩, ⟨155,170⟩, ⟨166,170⟩, ⟨221,237⟩, ⟨232,237⟩, ⟨293,318⟩, ⟨308,318⟩, ⟨309,317⟩, ⟨314,317⟩, ⟨323,336⟩, ⟨334,336⟩]
theorem rust_raw_Keep_exact : rawKeep = rustKeep.map rawSpanFor := by decide

def rawInspect : List Span := [⟨97,105⟩, ⟨155,170⟩, ⟨166,170⟩, ⟨221,237⟩, ⟨232,237⟩, ⟨293,318⟩, ⟨308,318⟩, ⟨309,317⟩, ⟨314,317⟩, ⟨323,336⟩, ⟨334,336⟩]
theorem rust_raw_Inspect_exact : rawInspect = rustInspect.map rawSpanFor := by decide

def rawRival : List Span := [⟨97,105⟩, ⟨155,170⟩, ⟨166,170⟩, ⟨220,236⟩, ⟨231,236⟩, ⟨287,303⟩, ⟨298,303⟩, ⟨359,386⟩, ⟨374,386⟩, ⟨375,385⟩, ⟨380,385⟩, ⟨391,406⟩, ⟨402,406⟩]
theorem rust_raw_Rival_exact : rawRival = rustRival.map rawSpanFor := by decide

def rawSpare : List Span := [⟨97,105⟩, ⟨155,170⟩, ⟨166,170⟩, ⟨221,237⟩, ⟨232,237⟩, ⟨293,318⟩, ⟨308,318⟩, ⟨309,317⟩, ⟨314,317⟩, ⟨323,336⟩, ⟨334,336⟩, ⟨509,517⟩]
theorem rust_raw_Spare_exact : rawSpare = rustSpare.map rawSpanFor := by decide

def rawSpareNominal : List Span := [⟨97,105⟩, ⟨155,170⟩, ⟨166,170⟩, ⟨221,237⟩, ⟨232,237⟩, ⟨293,318⟩, ⟨308,318⟩, ⟨309,317⟩, ⟨314,317⟩, ⟨323,336⟩, ⟨334,336⟩, ⟨509,517⟩, ⟨567,582⟩, ⟨578,582⟩]
theorem rust_raw_SpareNominal_exact : rawSpareNominal = rustSpareNominal.map rawSpanFor := by decide

def rawSpareList : List Span := [⟨97,105⟩, ⟨155,170⟩, ⟨166,170⟩, ⟨221,237⟩, ⟨232,237⟩, ⟨293,318⟩, ⟨308,318⟩, ⟨309,317⟩, ⟨314,317⟩, ⟨323,336⟩, ⟨334,336⟩, ⟨509,517⟩, ⟨572,599⟩, ⟨587,599⟩, ⟨588,598⟩, ⟨593,598⟩, ⟨604,619⟩, ⟨615,619⟩]
theorem rust_raw_SpareList_exact : rawSpareList = rustSpareList.map rawSpanFor := by decide

def rawUnicode : List Span := [⟨97,105⟩, ⟨155,170⟩, ⟨166,170⟩, ⟨224,240⟩, ⟨235,240⟩, ⟨296,321⟩, ⟨311,321⟩, ⟨312,320⟩, ⟨317,320⟩, ⟨326,339⟩, ⟨337,339⟩]
theorem rust_raw_Unicode_exact : rawUnicode = rustUnicode.map rawSpanFor := by decide

def rawDuplicate : List Span := [⟨97,105⟩, ⟨155,170⟩, ⟨166,170⟩, ⟨221,237⟩, ⟨232,237⟩, ⟨293,318⟩, ⟨308,318⟩, ⟨309,317⟩, ⟨314,317⟩, ⟨323,336⟩, ⟨334,336⟩, ⟨392,417⟩, ⟨407,417⟩, ⟨408,416⟩, ⟨413,416⟩, ⟨422,435⟩, ⟨433,435⟩]
theorem rust_raw_Duplicate_exact : rawDuplicate = rustDuplicate.map rawSpanFor := by decide

def rawFixtures : List (((String × File) × List Mark) × List Span) :=
  [(cstFixtures[0],rawSeed),
   (cstFixtures[1],rawStone),
   (cstFixtures[2],rawClosed),
   (cstFixtures[3],rawMismatch),
   (cstFixtures[4],rawKeep),
   (cstFixtures[5],rawInspect),
   (cstFixtures[6],rawRival),
   (cstFixtures[7],rawSpare),
   (cstFixtures[8],rawSpareNominal),
   (cstFixtures[9],rawSpareList),
   (cstFixtures[10],rawUnicode),
   (cstFixtures[11],rawDuplicate)]

theorem raw_table_is_complete
    {e : ((String × File) × List Mark) × List Span} (h : e ∈ rawFixtures) :
    e.1 ∈ cstFixtures ∧ e.2 = e.1.2.map rawSpanFor := by
  simp only [rawFixtures,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst e
  · exact ⟨List.getElem_mem _,rust_raw_Seed_exact⟩
  · exact ⟨List.getElem_mem _,rust_raw_Stone_exact⟩
  · exact ⟨List.getElem_mem _,rust_raw_Closed_exact⟩
  · exact ⟨List.getElem_mem _,rust_raw_Mismatch_exact⟩
  · exact ⟨List.getElem_mem _,rust_raw_Keep_exact⟩
  · exact ⟨List.getElem_mem _,rust_raw_Inspect_exact⟩
  · exact ⟨List.getElem_mem _,rust_raw_Rival_exact⟩
  · exact ⟨List.getElem_mem _,rust_raw_Spare_exact⟩
  · exact ⟨List.getElem_mem _,rust_raw_SpareNominal_exact⟩
  · exact ⟨List.getElem_mem _,rust_raw_SpareList_exact⟩
  · exact ⟨List.getElem_mem _,rust_raw_Unicode_exact⟩
  · exact ⟨List.getElem_mem _,rust_raw_Duplicate_exact⟩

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
