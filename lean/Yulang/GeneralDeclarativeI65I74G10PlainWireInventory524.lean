import Yulang.GeneralDeclarativeI65I74G08WholePlainFrameHead518

namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524

open WholeMerge517
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWhere319 (Capture)

def firstWrittenPlainTag524 : Pattern → Option Nat
  | .variant k (.var _) => some k
  | .join l _ => firstWrittenPlainTag524 l
  | _ => none

theorem the_first_authored_plain_tag_is_exact_for_every_original_plain_tree524
    (tag : Nat) (tree : PlainTagTree517) :
    firstWrittenPlainTag524 (authoredPlainTagTree517 tag tree) = some tag := by
  induction tree with
  | binder => rfl
  | merge _ _ here _ => exact here

def physicalTagRows524 (rows : List Equation) (root tag : Nat) : List Nat :=
  (List.range rows.length).filter fun j => (readActualTagPayloadRow517 rows j root tag).isSome

theorem the_literal_variable_tag_row_occurs_in_the_finite_source_inventory524
    (rows : List Equation) {i root tag payload}
    (actual : rows[i]? = some (PlainMerged416.variantRow416 root tag payload)) :
    i ∈ physicalTagRows524 rows root tag := by
  have ok := (actual_tag_payload_row_read_is_the_physically_written_row517 ..).mpr actual
  have hasTag : (readActualTagPayloadRow517 rows i root tag).isSome = true := by
    obtain ⟨_,got,_⟩ := Option.map_eq_some_iff.mp ok
    simp [got]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp actual).choose,hasTag⟩

/-- Enumerate physical origin and row candidates, restricting the three
tag rows to their actual possible endpoints. The physical checker
subsequently validates the exact source issuer, target, and payload. -/
def physicalPlainWireInventory524 (s : I72.State) (i : Nat) (arg : Capture) (tag : Nat) :
    List WholeTagRowWire517 :=
  let rs := s.core.current.ordinary.equations
  (List.range s.core.origins.length).flatMap fun origin =>
    (physicalTagRows524 rs arg.lower tag).flatMap fun lo =>
      (physicalTagRows524 rs arg.center tag).flatMap fun mid =>
        (physicalTagRows524 rs arg.upper tag).flatMap fun hi =>
          (List.range rs.length).map fun written => ⟨i,origin,lo,mid,hi,written⟩

theorem each_real_physical_plain_witness_is_in_the_original_inventory524
    {s : I72.State} {q : I72.Request} {w : WholeTagRowWire517} {tag : Nat}
    (physical : PhysicalTaggedWhole517 s q w tag) :
    w ∈ physicalPlainWireInventory524 s w.argument physical.arg tag := by
  simp only [physicalPlainWireInventory524,List.mem_flatMap,List.mem_map,List.mem_range]
  exact ⟨w.origin,(List.getElem?_eq_some_iff.mp physical.atOrigin).choose,
    w.lower,the_literal_variable_tag_row_occurs_in_the_finite_source_inventory524 _ physical.lowerRow,
    w.center,the_literal_variable_tag_row_occurs_in_the_finite_source_inventory524 _ physical.centerRow,
    w.upper,the_literal_variable_tag_row_occurs_in_the_finite_source_inventory524 _ physical.upperRow,
    w.writtenJoin,(List.getElem?_eq_some_iff.mp physical.actualMerge).choose,by cases w; rfl⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524
