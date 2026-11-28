import Yulang.GeneralDeclarativeI65I74DirectOriginalSpan497
import Yulang.GeneralDeclarativeI65I74ExactOriginalWhereWire497

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeWitnessOrigins350 (Table Attached)
open RetainedFull445 (FullProblem)

def directOriginalAvailabilityAt497 (p : FullProblem) (t : Table)
    (i : Nat) (positions : Nat × Nat × Nat) : Option OriginalAvailabilityReceipt497 := do
  let a ← readOriginalSpanAt497 p.old positions
  let c ← decodeOriginalTail497 p (a.names .lower) i
  availabilityReceiptFrom497 a c (inspectOriginalTailCell497 p a c t)

theorem direct_original_availability_has_exact_indexed_meaning497
    {p : FullProblem} {t : Table} (att : Attached p.old.state.core.current.ordinary t)
    (safe : ¬RootCycle p.old.state p.old.root) (i : Nat) (positions : Nat × Nat × Nat)
    (r : OriginalAvailabilityReceipt497) :
    directOriginalAvailabilityAt497 p t i positions = some r ↔
      r.span.originIndices497 = positions ∧ OriginalAvailabilityMeaning497 att i r := by
  simp only [directOriginalAvailabilityAt497,bind,Option.bind_eq_some_iff,
    availability_receipt_constructor_exact497]
  constructor
  · rintro ⟨a,read,c,decoded,spanEq,claimEq,found⟩
    have idx := (original_span_indexed_read_is_exact497 ..).mp read |>.1
    have current := (decode_original_tail_exact497 ..).mp decoded
    rw [original_cell_inspection_is_c496_off_raw_root497 _ _ _ _ safe,spanEq,claimEq] at found
    rw [spanEq] at idx current
    rw [claimEq] at current
    exact ⟨idx,current.1,current.2,(check_original_where_report_exact496 att ..).mp (decide_eq_true found)⟩
  · rintro ⟨physical,idx,shape,rel⟩
    have span := availability_meaning_implies_its_own_full_span497
      (show OriginalAvailabilityMeaning497 att i r from ⟨idx,shape,rel⟩)
    have source : OriginalSpanOrigins497 p.old r.span := ⟨span.1,fun m => (span.2.2.2.2 m).1⟩
    refine ⟨r.span,(original_span_indexed_read_is_exact497 ..).mpr ⟨physical,source⟩,
      r.claim,(decode_original_tail_exact497 ..).mpr ⟨idx,shape⟩,rfl,rfl,?_⟩
    rw [original_cell_inspection_is_c496_off_raw_root497 _ _ _ _ safe]
    exact of_decide_eq_true ((check_original_where_report_exact496 att ..).mpr rel)

def checkDirectOriginalAvailabilityWire497 (p : FullProblem) (t : Table)
    (r : OriginalAvailabilityWire497) : Bool :=
  (directOriginalAvailabilityAt497 p t r.index r.originIndices).any
    (fun localRead => decide (localRead.wire = r))

theorem direct_original_availability_wire_is_exact497
    {p : FullProblem} {t : Table} (att : Attached p.old.state.core.current.ordinary t)
    (safe : ¬RootCycle p.old.state p.old.root) (w : OriginalAvailabilityWire497) :
    checkDirectOriginalAvailabilityWire497 p t w = true ↔
      ∃ r, OriginalAvailabilityMeaning497 att w.index r ∧ r.wire = w := by
  simp only [checkDirectOriginalAvailabilityWire497,Option.any_eq_true,
    direct_original_availability_has_exact_indexed_meaning497 att safe,decide_eq_true_eq]
  constructor
  · rintro ⟨r,⟨_,rel⟩,eq⟩
    exact ⟨r,rel,eq⟩
  · rintro ⟨r,rel,eq⟩
    exact ⟨r,⟨congrArg OriginalAvailabilityWire497.originIndices eq,rel⟩,eq⟩

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
