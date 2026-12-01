import Yulang.GeneralDeclarativeI65I74G21ExecutableJointEffectFailures545
import Yulang.GeneralDeclarativeI65I74G21CapturedEffectQuery545

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State Model Fits)
open Common (Occurrence)

def answerCapturedJoint (s : State) (table : List (List Occurrence)) (qs : List SourceQuery) : Option Bool := do
  let (k,cs,_) ← capturedFrameData s
  pure (recognizeJointFailures table (capturedPremises k cs) (qs.map lowerQuestion))

def materializeCapturedJoint (s : State) (seed : Model) (table : List (List Occurrence))
    (qs : List SourceQuery) : Option Model := do
  let (k,cs,_) ← capturedFrameData s
  let row ← materializeJointFailures table (capturedPremises k cs) (qs.map lowerQuestion)
  pure (rebuildCaptured s seed row)

theorem a_captured_batch_refutation_is_exactly_one_actual_original_model_refuting_every_query
    {s : State} {seed : Model} {k : CapturedArrow} {cs kept} {table : List (List Occurrence)}
    (data : capturedFrameData s = some (k,cs,kept))
    (cap : k.assigns seed.assignment (supportRows table)) (seedOk : Fits (retainedValueSeedFrame543 s kept) seed)
    (qs : List SourceQuery) :
    answerCapturedJoint s table qs = some true ↔
      ∃ m, ScopedFit s seed m ∧ ∀ q ∈ qs, ¬ sourceQueryHolds q m := by
  have computed : answerCapturedJoint s table qs =
      some (recognizeJointFailures table (capturedPremises k cs) (qs.map lowerQuestion)) := by
    unfold answerCapturedJoint
    rw [data]
    rfl
  rw [computed,Option.some.injEq,executable_joint_refutation_is_exact_for_a_single_original_row_assignment]
  constructor
  · rintro ⟨r,fit,qsNo⟩
    let m := rebuildCaptured s seed r
    refine ⟨m,(every_solution_in_the_captured_frame_reconstructs_a_scoped_original_fit data cap seedOk fit).1,?_⟩
    intro q hq yes
    exact qsNo _ (List.mem_map_of_mem hq)
      ((lowered_query_reads_the_actual_written_source_row_goal q m (supportRows table)).mpr yes)
  · rintro ⟨m,fit,qsNo⟩
    refine ⟨fun n => (m.assignment n).2,every_scoped_original_fit_checks_its_derived_fixed_row_constraints data cap fit,?_⟩
    intro q hq yes
    obtain ⟨original,member,rfl⟩ := List.mem_map.mp hq
    exact qsNo _ member
      ((lowered_query_reads_the_actual_written_source_row_goal original m (supportRows table)).mp yes)

theorem materialized_captured_batch_counterfit_keeps_all_original_values_and_native_syntax
    {s : State} {seed out : Model} {k : CapturedArrow} {cs kept} {table : List (List Occurrence)}
    {qs : List SourceQuery} (data : capturedFrameData s = some (k,cs,kept))
    (cap : k.assigns seed.assignment (supportRows table)) (seedOk : Fits (retainedValueSeedFrame543 s kept) seed)
    (got : materializeCapturedJoint s seed table qs = some out) :
    ScopedFit s seed out ∧ out.nativeSyntax = seed.nativeSyntax ∧ ∀ q ∈ qs, ¬ sourceQueryHolds q out := by
  unfold materializeCapturedJoint at got
  rw [data] at got
  change (do let r ← materializeJointFailures table (capturedPremises k cs) (qs.map lowerQuestion)
             pure (rebuildCaptured s seed r)) = some out at got
  obtain ⟨r,h,done⟩ := Option.bind_eq_some_iff.mp got
  cases Option.some.inj done
  obtain ⟨ok,no⟩ := a_materialized_joint_refutation_replays_every_failure_in_the_same_real_assignment h
  obtain ⟨scopeOk,nativeEq⟩ := every_solution_in_the_captured_frame_reconstructs_a_scoped_original_fit data cap seedOk ok
  refine ⟨scopeOk,nativeEq,?_⟩
  intro q hq yes
  exact no _ (List.mem_map_of_mem hq)
    ((lowered_query_reads_the_actual_written_source_row_goal q _ (supportRows table)).mpr yes)

theorem every_true_captured_batch_refutation_can_materialize_one_original_row_model
    {s : State} {seed : Model} {k : CapturedArrow} {cs kept} {table : List (List Occurrence)}
    {qs : List SourceQuery} (data : capturedFrameData s = some (k,cs,kept))
    (trueAnswer : answerCapturedJoint s table qs = some true) :
    ∃ m, materializeCapturedJoint s seed table qs = some m := by
  unfold answerCapturedJoint at trueAnswer
  rw [data] at trueAnswer
  have found : recognizeJointFailures table (capturedPremises k cs) (qs.map lowerQuestion) = true :=
    Option.some.inj trueAnswer
  obtain ⟨r,hr⟩ := (executable_joint_witness_materializes_exactly_when_joint_refutation_is_true table
    (capturedPremises k cs) (qs.map lowerQuestion)).mpr found
  refine ⟨rebuildCaptured s seed r,?_⟩
  unfold materializeCapturedJoint
  rw [data]
  change (do let r' ← materializeJointFailures table (capturedPremises k cs) (qs.map lowerQuestion)
             pure (rebuildCaptured s seed r')) = _
  rw [hr]; rfl

end Yulang.G21OriginalKind535.FixedEffect545
