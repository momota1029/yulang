import Yulang.GeneralDeclarativeI65I74DirectOriginalWhereCheck497
import Yulang.GeneralDeclarativeI65I74OriginalInventoryRelease497

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeWitnessOrigins350 (Table Attached)
open GeneralDeclarativeLowerKnown321 (Tag)
open RetainedFull445 (FullProblem)

private theorem direct_wire_one_way_same_visibility497
    {p : FullProblem} {old now : Table}
    (right : Attached p.old.state.core.current.ordinary now)
    (same : ∀ row, row ∈ GeneralDeclarativeWitnessOrigins350.visible old ↔
      row ∈ GeneralDeclarativeWitnessOrigins350.visible now)
    (w : ExactOriginalWhereWire497)
    (yes : checkDirectOriginalWhereWire497 p old w = true) :
    checkDirectOriginalWhereWire497 p now w = true := by
  have before := (direct_original_where_check_iff_independent_meaning497 p old w).mp yes
  apply (direct_original_where_check_iff_independent_meaning497 p now w).mpr
  cases w with
  | rawRootCycle => exact before
  | availability w =>
    obtain ⟨earlier,r,⟨idx,shape,rel⟩,eq⟩ := before
    let outcome := r.availability.report r.digest
    have check := of_decide_eq_true ((check_original_where_report_exact496 earlier r.span r.claim outcome).mpr rel)
    have current := (original_where_report_ignores_visibility_encoding496 r.span r.claim earlier right same).symm.trans check
    exact ⟨right,r,⟨idx,shape,(check_original_where_report_exact496 right ..).mp (decide_eq_true current)⟩,eq⟩
  | mismatch w =>
    obtain ⟨safe,earlier,r,rel,eq⟩ := before
    have mem := (original_center_conflicts_at_its_real_cell_are_exact497 earlier w.index r).mpr rel
    have current := an_original_center_conflict_receipt_persists_under_growing_visibility497
      earlier right (fun row here => (same row).mp here) mem
    exact ⟨safe,right,r,(original_center_conflicts_at_its_real_cell_are_exact497 right w.index r).mp current,eq⟩

theorem the_same_visible_rows_accept_the_same_exact_original_wires497
    {p : FullProblem} {old now : Table}
    (left : Attached p.old.state.core.current.ordinary old)
    (right : Attached p.old.state.core.current.ordinary now)
    (same : ∀ row, row ∈ GeneralDeclarativeWitnessOrigins350.visible old ↔
      row ∈ GeneralDeclarativeWitnessOrigins350.visible now)
    (w : ExactOriginalWhereWire497) :
    checkDirectOriginalWhereWire497 p old w = checkDirectOriginalWhereWire497 p now w :=
  Bool.eq_iff_iff.mpr
    ⟨direct_wire_one_way_same_visibility497 right same w,
     direct_wire_one_way_same_visibility497 left (fun row => (same row).symm) w⟩

theorem a_checked_positive_original_mismatch_wire_persists_under_visibility_growth497
    {p : FullProblem} {old now : Table} {w : OriginalCenterConflictWire497}
    (right : Attached p.old.state.core.current.ordinary now)
    (incl : GeneralDeclarativeWitnessOrigins350.visible old ⊆
      GeneralDeclarativeWitnessOrigins350.visible now)
    (yes : checkDirectOriginalWhereWire497 p old (.mismatch w) = true) :
    checkDirectOriginalWhereWire497 p now (.mismatch w) = true := by
  obtain ⟨safe,left,r,rel,eq⟩ := (direct_original_where_check_iff_independent_meaning497 ..).mp yes
  have mem := (original_center_conflicts_at_its_real_cell_are_exact497 left w.index r).mpr rel
  have new := an_original_center_conflict_receipt_persists_under_growing_visibility497 left right incl mem
  exact (direct_original_where_check_iff_independent_meaning497 ..).mpr
    ⟨safe,right,r,(original_center_conflicts_at_its_real_cell_are_exact497 right w.index r).mp new,eq⟩

theorem availability_wire_transport_never_changes_the_original_digest497
    {p : FullProblem} {old now : Table} {w : OriginalAvailabilityWire497}
    (right : Attached p.old.state.core.current.ordinary now)
    (incl : GeneralDeclarativeWitnessOrigins350.visible old ⊆
      GeneralDeclarativeWitnessOrigins350.visible now)
    (m : I72.Model) (fit : Fits p.old.state m)
    (yes : checkDirectOriginalWhereWire497 p old (.availability w) = true) :
    checkDirectOriginalWhereWire497 p now (.availability w) = true ∨
      (w.state = .delayed ∧
       checkDirectOriginalWhereWire497 p now (.availability {w with state := .ready}) = true ∧
       ∃ tag : Tag, ProjectedConstructorChange496 (old := old) right w.whereDigest.lower tag) := by
  have prior := (direct_original_where_check_iff_independent_meaning497 ..).mp yes
  have safe := availability_wire_meaning_is_off_the_actual_raw_root497 prior
  obtain ⟨left,r,meaning,eq⟩ := prior
  have mem := (original_availability_enumeration_is_complete_and_exact497 left safe w.index r).mpr meaning
  rcases an_available_literal_receipt_preserves_its_exact_coordinates_under_release497 right
      (left := left) incl safe m fit mem with unchanged|⟨delayed,promoted,why⟩
  · exact .inl ((direct_original_where_check_iff_independent_meaning497 ..).mpr
      ⟨right,r,(original_availability_enumeration_is_complete_and_exact497 right safe w.index r).mp unchanged,eq⟩)
  · have nowCorrect := (original_availability_enumeration_is_complete_and_exact497 right safe w.index r.promoted).mp promoted
    have wireEq : r.promoted.wire = {w with state := .ready} := by
      rw [← eq]
      rfl
    have digest : r.digest = originalWhereDigest496 p r.span r.claim := by
      rcases r with ⟨span,c,status,sig⟩
      cases status <;> exact meaning.2.2.2.2
    have low : r.span.tail.lower = w.whereDigest.lower :=
      congrArg OriginalWhereDigest496.lower (digest.symm.trans (congrArg OriginalAvailabilityWire497.whereDigest eq))
    rw [low] at why
    exact .inr ⟨(congrArg OriginalAvailabilityWire497.state eq).symm.trans delayed,
      (direct_original_where_check_iff_independent_meaning497 ..).mpr ⟨right,r.promoted,nowCorrect,wireEq⟩,why⟩

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
