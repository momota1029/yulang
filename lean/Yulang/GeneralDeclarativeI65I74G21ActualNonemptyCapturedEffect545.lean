import Yulang.GeneralDeclarativeI65I74G21CapturedEffectQuery545
import Yulang.GeneralDeclarativeI65I74G21ActualEnforcedAnchorFixture544

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State Model Fits)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal)
open Core.PresenceGeneration (RowTerm)
open PresenceNormalForm (Atom)
open Yulang.G21OriginalKind535.Actual
open Yulang.G21OriginalKind535.Actual.Cyclic537

def firstMarker : Common.Occurrence := (100,[3])
def secondMarker : Common.Occurrence := (102,[-2])
def sampleTable : List (List Common.Occurrence) := [[firstMarker,secondMarker],[secondMarker]]
def realCapture : CapturedArrow :=
  ⟨51,31,9,42,.base .int,.base .int,.join (.var 5) (.var 13),.var 7⟩

def goodOriginalRows : List UnionRowConstraint541 := [(.var 13,.var 5)]
def impossibleOriginalRows : List UnionRowConstraint541 :=
  goodOriginalRows ++ [(.var 7,.empty)]

def fixedCaptureSource (cs : List UnionRowConstraint541) : State :=
  let b := stateWithOriginalRows539 (actualRetainedSourceAtom543 :: cs.map sourceUnionAtom542)
  {b with current := {b.current with visible :=
    [⟨51,31,9,[.value (.var 42)]⟩,⟨51,31,9,[.value (.arrow (.base .int)
      (.join (.var 5) (.var 13)) (.base .int) (.var 7))]⟩]}}

def fixedCaptureSeed : Model :=
  {nativeOnlyAliasSeed543 with assignment := fun n =>
    (if n = 42 then CommonNominalFullCarrier.arrow (.base .int)
      (supportRows sampleTable 0) (.base .int) (supportRows sampleTable 1)
      else (nativeOnlyAliasSeed543.assignment n).1,(nativeOnlyAliasSeed543.assignment n).2)}

theorem the_nonempty_capture_is_the_actual_arrow_value_in_the_original_seed :
    realCapture.assigns fixedCaptureSeed.assignment (supportRows sampleTable) ∧
    supportRows sampleTable 0 firstMarker ∧ supportRows sampleTable 1 secondMarker ∧
    ¬ supportRows sampleTable 1 firstMarker :=
  ⟨rfl,by simp [supportRows,sampleTable],by simp [supportRows,sampleTable],by simp [supportRows,sampleTable,firstMarker,secondMarker]⟩

theorem actual_old_native_seed_conditions_do_not_set_the_new_free_rows
    (cs : List UnionRowConstraint541) :
    Fits (retainedValueSeedFrame543 (fixedCaptureSource cs) [actualRetainedSourceAtom543]) fixedCaptureSeed := by
  have prior := actual_original_native_seed_checks_the_real_retained_value_atom543
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,prior.2⟩
  · intro atom h
    change atom ∈ [actualRetainedSourceAtom543] at h
    obtain rfl := List.mem_singleton.mp h
    exact CommonNominalFullCarrier.subtype_refl _
  · intro _ bad
    cases bad
  · intro eq h
    change eq ∈ [sameNumberRaw537,secondRawNominal537,rawLeaf] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact existing_kernel_recursive_block_is_equivalent_to_its_one_step_unfolding537
    · exact existing_kernel_recursive_block_is_equivalent_to_its_one_step_unfolding537
    · exact ⟨CommonNominalFullCarrier.subtype_refl _,CommonNominalFullCarrier.subtype_refl _⟩
  · intro _ impossible
    cases impossible

theorem both_actual_captured_programs_are_read_from_their_source :
    capturedFrameData (fixedCaptureSource goodOriginalRows) =
      some (realCapture,goodOriginalRows,[actualRetainedSourceAtom543]) ∧
    capturedFrameData (fixedCaptureSource impossibleOriginalRows) =
      some (realCapture,impossibleOriginalRows,[actualRetainedSourceAtom543]) :=
  ⟨rfl,rfl⟩

def positiveQuery : SourceQuery := (.var 7,.join (.var 5) (.var 13))
def negativeQuery : SourceQuery := (.var 5,.var 7)

theorem three_executable_original_answers_include_true_refuted_and_inconsistent_with_the_fixed_value :
    answerCaptured (fixedCaptureSource goodOriginalRows) sampleTable positiveQuery = some .implied ∧
    answerCaptured (fixedCaptureSource goodOriginalRows) sampleTable negativeQuery = some .refuted ∧
    answerCaptured (fixedCaptureSource impossibleOriginalRows) sampleTable negativeQuery = some .noModel :=
  ⟨by decide,by decide,by decide⟩

theorem the_original_incompatible_captured_source_has_no_scoped_fit_and_no_executable_counterfit :
    (¬ ∃ m, ScopedFit (fixedCaptureSource impossibleOriginalRows) fixedCaptureSeed m) ∧
    materializeCapturedCounterfit (fixedCaptureSource impossibleOriginalRows) fixedCaptureSeed sampleTable negativeQuery = none := by
  exact ⟨(every_scoped_captured_answer_has_the_original_source_fit_and_refutation_meaning
      both_actual_captured_programs_are_read_from_their_source.2
      the_nonempty_capture_is_the_actual_arrow_value_in_the_original_seed.1
      (actual_old_native_seed_conditions_do_not_set_the_new_free_rows _) negativeQuery).1.mp
      three_executable_original_answers_include_true_refuted_and_inconsistent_with_the_fixed_value.2.2,rfl⟩

theorem the_actual_executable_captured_counterexample_is_an_original_fit_preserving_the_nonempty_arrow :
    ∃ m, materializeCapturedCounterfit (fixedCaptureSource goodOriginalRows) fixedCaptureSeed sampleTable negativeQuery = some m ∧
      ScopedFit (fixedCaptureSource goodOriginalRows) fixedCaptureSeed m ∧
      m.nativeSyntax = fixedCaptureSeed.nativeSyntax ∧ ¬ sourceQueryHolds negativeQuery m := by
  have low := (executable_fixed_effect_counterfit_returns_exactly_in_the_refuted_case
    sampleTable (capturedPremises realCapture goodOriginalRows) (lowerQuestion negativeQuery)).mpr
      (by decide)
  obtain ⟨r,got⟩ := low
  let m := rebuildCaptured (fixedCaptureSource goodOriginalRows) fixedCaptureSeed r
  have answer : materializeCapturedCounterfit (fixedCaptureSource goodOriginalRows)
      fixedCaptureSeed sampleTable negativeQuery = some m := by
    unfold materializeCapturedCounterfit
    rw [both_actual_captured_programs_are_read_from_their_source.1]
    change (do let r' ← executeCounterfit sampleTable (capturedPremises realCapture goodOriginalRows)
                  (lowerQuestion negativeQuery)
               pure (rebuildCaptured (fixedCaptureSource goodOriginalRows) fixedCaptureSeed r')) = some m
    rw [got]; rfl
  exact ⟨m,answer,materialized_captured_counterfit_is_a_real_original_scoped_model_preserving_native_syntax
    both_actual_captured_programs_are_read_from_their_source.1
    the_nonempty_capture_is_the_actual_arrow_value_in_the_original_seed.1
    (actual_old_native_seed_conditions_do_not_set_the_new_free_rows _) answer⟩

end Yulang.G21OriginalKind535.FixedEffect545
