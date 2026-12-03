import Yulang.GeneralDeclarativeI65I74SurfaceA2S5LegacyBoundary610
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5CanonicalExamples610
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5CanonicalSeparation610

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Canonical610.Legacy.Examples
open SurfaceA2Goal594 S1 S1.File596 S4 S5 Childless Packet609
open SurfaceA2Goal594.Actual
set_option maxRecDepth 20000
set_option maxHeartbeats 22000000

theorem unchanged_frozen_theorem_applies_to_the_written_spare_fixture :
    ∃ k p r w, k.lower I116.Examples.noImpl 12 = some p ∧
      I116.ExactFileEvidence I116.Examples.noImpl 12 seedCall p r w ∧
      I116.checkOriginalFile k I116.Examples.noImpl 12 r w = true :=
  I116.Examples.new_goal_really_applies_to_spare unchanged_surface_no_false_rejection_A594I116_holds

theorem the_frozen_witness_certifies_the_real_spare_call_with_no_spare_impl :
    ∃ p r w, frozenWitnessRunner.lower I116.Examples.noImpl 12 = some p ∧
      I116.ExactFileEvidence I116.Examples.noImpl 12 seedCall p r w ∧
      I116.checkOriginalFile frozenWitnessRunner I116.Examples.noImpl 12 r w = true := by
  obtain ⟨s,a,pos,_,_,_⟩ := I116.Examples.spare_is_a_real_positive_file
  have sc := I116.Examples.spare_controls_well_scoped.1
  have call := I116.Examples.spare_call_at_12
  obtain ⟨p,r,w,lower,ev,_,_,_,_⟩ :=
    every_i116_positive_source_has_a_prepared_packet_with_its_canonical_evidence
      (authored_scope_has_exact_range sc) call pos
  exact ⟨p,r,w,lower,ev,
    (frozen_witness_file_entry_recomputes_the_actual_prepared_original sc call).mpr ⟨p,lower,ev⟩⟩

theorem fixed_legacy_and_physical_file_entries_differ_at_a_real_written_literal :
    let f := Childless.Examples.actualDirect609
    ∃ p r w w', frozenWitnessRunner.lower f 4 = some p ∧ w ≠ w' ∧
      I116.checkOriginalFile frozenWitnessRunner f 4 r w = true ∧
      I116.checkOriginalFile frozenWitnessRunner f 4 r w' = true ∧
      I116.checkOriginalFile runner f 4 r w = true ∧
      I116.checkOriginalFile runner f 4 r w' = false := by
  dsimp only
  let f := Childless.Examples.actualDirect609
  let root := Childless.Examples.rootAt609 f 2
  let a := actualAfter f recLabelCall
  let b := f.text.toByteArray
  have sc := Childless.Examples.actual_direct_file_has_original_scope
  have auth := authored_scope_has_exact_range sc
  have call : CallAt f 4 recLabelCall := rfl
  have picked : I116.sourceHeadPick f recLabelCall = some ⟨root,none⟩ := by decide
  have chosen : I116.SourceAccepts f recLabelCall ⟨root,none⟩ a := by decide
  have written : a.writes ≠ [] := by decide
  obtain ⟨t,prep,ok,_,afterAt,_,exact⟩ :=
    i116_accepted_no_child_has_its_fitted_direct_ticket auth call picked chosen
  cases physical : t.post.action with
  | noOutput =>
    have link := exact.effect.2.2.2.2.2
    cases payload : t.after.writes with
    | nil => exact False.elim (written (afterAt.symm ▸ payload))
    | cons w rest => simp [physical,payload] at link
  | literal e slot address val =>
    obtain ⟨p,r,w,w',lower,neq,ea,eb,strong,strong'⟩ :=
      a_genuine_direct_write_separates_old_evidence_from_the_canonical_entry auth call ok physical
    have eqEntry := original_file_runner_is_exactly_the_same_bytes_and_occurrence
      (r := r) (w := w) sc call
    have eqEntry' := original_file_runner_is_exactly_the_same_bytes_and_occurrence
      (r := r) (w := w') sc call
    refine ⟨p,r,w,w',lower,neq,?_,?_,eqEntry.trans strong,eqEntry'.trans strong'⟩
    · exact (frozen_witness_file_entry_recomputes_the_actual_prepared_original sc call).mpr ⟨p,lower,ea⟩
    · exact (frozen_witness_file_entry_recomputes_the_actual_prepared_original sc call).mpr ⟨p,lower,eb⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Canonical610.Legacy.Examples
