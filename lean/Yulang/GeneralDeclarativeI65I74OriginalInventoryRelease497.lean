import Yulang.GeneralDeclarativeI65I74OriginalWhereInventory497
import Yulang.GeneralDeclarativeI65I74OriginalWhereVisibility496

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeWitnessOrigins350 (Table Attached support visible_iff)
open GeneralDeclarativeOrigins321 (restriction)
open GeneralDeclarativeLowerKnown321 (Tag)
open RetainedFull445 (FullProblem)

theorem an_original_center_conflict_receipt_persists_under_growing_visibility497
    {p : FullProblem} {old now : Table} {i : Nat} {x : OriginalCenterConflict497}
    (left : Attached p.old.state.core.current.ordinary old)
    (right : Attached p.old.state.core.current.ordinary now)
    (incl : GeneralDeclarativeWitnessOrigins350.visible old ⊆
      GeneralDeclarativeWitnessOrigins350.visible now)
    (previous : x ∈ originalCenterConflictsAt497 p old i) :
    x ∈ originalCenterConflictsAt497 p now i := by
  obtain ⟨src,idx,shape,written,link,ne,tag⟩ :=
    (original_center_conflicts_at_its_real_cell_are_exact497 left i x).mp previous
  have transfer : (restriction (support left)).equations ⊆ (restriction (support right)).equations :=
    fun row present => (visible_iff right _).mpr (incl ((visible_iff left _).mp present))
  have transportAlias {a b : Nat} (prior : GeneralDeclarativeLowerKnown321.Alias (restriction (support left)) a b) :
      GeneralDeclarativeLowerKnown321.Alias (restriction (support right)) a b := by
    induction prior with
    | bounds lo hi => exact .bounds lo hi
    | forward row => exact .forward (transfer row)
    | backward row => exact .backward (transfer row)
    | trans _ _ a b => exact .trans a b
  exact (original_center_conflicts_at_its_real_cell_are_exact497 right i x).mpr
    ⟨src,idx,shape,transfer written,transportAlias link,ne,tag⟩

theorem a_new_center_receipt_was_enabled_by_an_actual_constructor_or_alias_row497
    {p : FullProblem} {old now : Table} {i : Nat} {x : OriginalCenterConflict497}
    (left : Attached p.old.state.core.current.ordinary old)
    (right : Attached p.old.state.core.current.ordinary now)
    (absent : x ∉ originalCenterConflictsAt497 p old i)
    (current : x ∈ originalCenterConflictsAt497 p now i) :
    (x.backed.equation ∈ GeneralDeclarativeWitnessOrigins350.visible now ∧
        x.backed.equation ∉ GeneralDeclarativeWitnessOrigins350.visible old) ∨
    NewlyUsableAlias496 (old := old) right x.center.point.field x.backed.equation.left := by
  obtain ⟨src,idx,shape,written,link,ne,tag⟩ :=
    (original_center_conflicts_at_its_real_cell_are_exact497 right i x).mp current
  by_cases prior : x.backed.equation ∈ GeneralDeclarativeWitnessOrigins350.visible old
  · rcases a_projected_alias_is_old_or_has_a_new_actual_step496 left right link with oldLink|changed
    · exact False.elim (absent ((original_center_conflicts_at_its_real_cell_are_exact497 left i x).mpr
        ⟨src,idx,shape,(visible_iff left _).mpr prior,oldLink,ne,tag⟩))
    · exact .inr changed
  · exact .inl ⟨(visible_iff right _).mp written,prior⟩

def OriginalAvailabilityReceipt497.promoted (r : OriginalAvailabilityReceipt497) :
    OriginalAvailabilityReceipt497 := {r with availability := .ready}

theorem an_available_literal_receipt_preserves_its_exact_coordinates_under_release497
    {p : FullProblem} {old now : Table} {i : Nat} {r : OriginalAvailabilityReceipt497}
    (left : Attached p.old.state.core.current.ordinary old)
    (right : Attached p.old.state.core.current.ordinary now)
    (incl : GeneralDeclarativeWitnessOrigins350.visible old ⊆
      GeneralDeclarativeWitnessOrigins350.visible now)
    (safe : ¬ RootCycle p.old.state p.old.root) (m : I72.Model) (fit : Fits p.old.state m)
    (previous : r ∈ originalAvailabilityAt497 p old i) :
    r ∈ originalAvailabilityAt497 p now i ∨
      (r.availability = .delayed ∧ r.promoted ∈ originalAvailabilityAt497 p now i ∧
       ∃ tag : Tag, ProjectedConstructorChange496 (old := old) right r.span.tail.lower tag) := by
  obtain ⟨idx,shape,report⟩ :=
    (original_availability_enumeration_is_complete_and_exact497 left safe i r).mp previous
  rcases r with ⟨a,c,avail,key⟩
  cases avail with
  | ready =>
    have check := (check_original_where_report_exact496 left a c (.lowerReady key)).mpr report
    have later := an_original_ready_report_is_stable_under_extra_visible_rows496 left right incl m fit check
    exact .inl ((original_availability_enumeration_is_complete_and_exact497 right safe i _).mpr
      ⟨idx,shape,(check_original_where_report_exact496 right a c (.lowerReady key)).mp later⟩)
  | delayed =>
    have check := (check_original_where_report_exact496 left a c (.lowerDelayed key)).mpr report
    rcases an_original_delayed_report_can_only_delay_or_read_at_the_same_site_after_release496
        left right incl m fit check with later|⟨later,reason⟩
    · exact .inl ((original_availability_enumeration_is_complete_and_exact497 right safe i _).mpr
        ⟨idx,shape,(check_original_where_report_exact496 right a c (.lowerDelayed key)).mp later⟩)
    · exact .inr ⟨rfl,(original_availability_enumeration_is_complete_and_exact497 right safe i _).mpr
        ⟨idx,shape,(check_original_where_report_exact496 right a c (.lowerReady key)).mp later⟩,reason⟩

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
