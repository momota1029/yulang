import Yulang.GeneralDeclarativeI65I74DirectOriginalAvailability497
import Yulang.GeneralDeclarativeI65I74DirectOriginalMismatch497
import Yulang.GeneralDeclarativeI65I74ExactOriginalWhereWireSound497

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeWitnessOrigins350 (Table Attached attach)
open RetainedFull445 (FullProblem)

def checkDirectOriginalWhereWire497 (p : FullProblem) (t : Table)
    (w : ExactOriginalWhereWire497) : Bool :=
  let s := p.old.state.core.current.ordinary
  if checkRawDemandCycle496 s p.old.root.demand then
    match w with
    | .rawRootCycle => true
    | _ => false
  else if (attach s t).isSome then
    match w with
    | .rawRootCycle => false
    | .availability r => checkDirectOriginalAvailabilityWire497 p t r
    | .mismatch r => checkDirectOriginalMismatchWire497 p t r
  else false

theorem direct_original_where_check_iff_independent_meaning497
    (p : FullProblem) (t : Table) (w : ExactOriginalWhereWire497) :
    checkDirectOriginalWhereWire497 p t w = true ↔ ExactOriginalWhereWireMeaning497 p t w := by
  unfold checkDirectOriginalWhereWire497
  dsimp only
  split
  · rename_i found
    have root := (check_raw_K2_is_original_RootCycle496 p).mp found
    cases w with
    | rawRootCycle => simpa [ExactOriginalWhereWireMeaning497] using root
    | availability _ =>
      simp only [Bool.false_eq_true,false_iff]
      exact fun h => availability_wire_meaning_is_off_the_actual_raw_root497 h root
    | mismatch _ => simp [ExactOriginalWhereWireMeaning497,root]
  · rename_i notFound
    have safe : ¬RootCycle p.old.state p.old.root :=
      fun h => notFound ((check_raw_K2_is_original_RootCycle496 p).mpr h)
    split
    · rename_i packet
      have ⟨att⟩ := (attachment_membership_guard_is_exact496 ..).mp packet
      cases w with
      | rawRootCycle => simp [ExactOriginalWhereWireMeaning497,safe]
      | availability r =>
        simp only [ExactOriginalWhereWireMeaning497]
        exact ⟨fun h => ⟨att,(direct_original_availability_wire_is_exact497 att safe r).mp h⟩,
          fun ⟨other,h⟩ => (direct_original_availability_wire_is_exact497 other safe r).mpr h⟩
      | mismatch r =>
        simp only [ExactOriginalWhereWireMeaning497]
        exact ⟨fun h => ⟨safe,att,(direct_original_mismatch_wire_is_exact497 att r).mp h⟩,
          fun ⟨_,other,h⟩ => (direct_original_mismatch_wire_is_exact497 other r).mpr h⟩
    · rename_i packet
      have noAtt : ¬ Nonempty (Attached p.old.state.core.current.ordinary t) :=
        fun toward => packet ((attachment_membership_guard_is_exact496 ..).mpr toward)
      cases w with
      | rawRootCycle => simp [ExactOriginalWhereWireMeaning497,safe]
      | availability _ =>
        simp only [ExactOriginalWhereWireMeaning497,Bool.false_eq_true,false_iff]
        intro ⟨att,_⟩
        exact noAtt ⟨att⟩
      | mismatch _ =>
        simp only [ExactOriginalWhereWireMeaning497,Bool.false_eq_true,false_iff]
        intro ⟨_,att,_⟩
        exact noAtt ⟨att⟩

theorem direct_and_exhaustive_original_where_checkers_agree_on_every_packet497
    (p : FullProblem) (t : Table) (w : ExactOriginalWhereWire497) :
    checkDirectOriginalWhereWire497 p t w = checkExactOriginalWhereWire497 p t w := by
  apply Bool.eq_iff_iff.mpr
  rw [direct_original_where_check_iff_independent_meaning497,
    exact_original_where_wire_iff_independent_meaning497]

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
