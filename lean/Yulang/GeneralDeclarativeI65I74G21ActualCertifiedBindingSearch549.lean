import Yulang.GeneralDeclarativeI65I74G21FixedBindingPresentationEquality549
import Yulang.GeneralDeclarativeI65I74G21ActualResolvedCaptureSource549

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
namespace Yulang.G21OriginalKind535.FixedEffect545
open Yulang.G21OriginalKind535.Actual.Cyclic537

def alternateClosedBinding : ResolvedArrowBinding :=
  ⟨.base .int,.base .int,.union (.occurrence secondMarker)
    (.union (.occurrence firstMarker) (.occurrence secondMarker)),
    .union (.occurrence secondMarker) (.occurrence secondMarker)⟩

theorem alternate_row_representation_has_the_same_actual_fixed_arrow :
    alternateClosedBinding.meaning = actualResolvedCaptureBinding.meaning := by
  have a : alternateClosedBinding.incoming.row = (fun o => o ∈ [secondMarker,firstMarker,secondMarker]) :=
    (the_collected_effect_row_is_the_independent_written_occurrence_predicate rfl).symm
  have b : alternateClosedBinding.outgoing.row = (fun o => o ∈ [secondMarker,secondMarker]) :=
    (the_collected_effect_row_is_the_independent_written_occurrence_predicate rfl).symm
  have c : actualResolvedCaptureBinding.incoming.row = (fun o => o ∈ [firstMarker,secondMarker]) :=
    (the_collected_effect_row_is_the_independent_written_occurrence_predicate rfl).symm
  have d : actualResolvedCaptureBinding.outgoing.row = (fun o => o ∈ [secondMarker]) :=
    (the_collected_effect_row_is_the_independent_written_occurrence_predicate rfl).symm
  unfold ResolvedArrowBinding.meaning
  rw [a,b,c,d]
  have x : (fun o => o ∈ [secondMarker,firstMarker,secondMarker]) =
      (fun o => o ∈ [firstMarker,secondMarker]) := by
    funext o
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    apply propext
    constructor
    · rintro (h|h|h)
      · exact .inr h
      · exact .inl h
      · exact .inr h
    · rintro (h|h)
      · exact .inr (.inl h)
      · exact .inl h
  have y : (fun o => o ∈ [secondMarker,secondMarker]) = (fun o => o ∈ [secondMarker]) := by
    funext o
    simp
  rw [x,y]
  rfl

def twoValidPresentations : ResolvedBindingDatabase :=
  [(42,actualResolvedCaptureBinding),(42,alternateClosedBinding)]

theorem both_different_presentations_are_certified_in_the_same_original_assignment :
    twoValidPresentations.AgreesWith fixedCaptureSeed.assignment := by
  intro e m
  simp only [twoValidPresentations,List.mem_cons,List.not_mem_nil,or_false] at m
  have old : (fixedCaptureSeed.assignment 42).1 = actualResolvedCaptureBinding.meaning :=
    the_written_closed_effects_describe_the_preexisting_fixed_assignment _ (List.Mem.head _)
  rcases m with rfl|rfl
  · exact old
  · exact old.trans alternate_row_representation_has_the_same_actual_fixed_arrow.symm

theorem same_fixed_arrow_two_database_orders_produce_the_same_real_refutation :
    answerFromCertifiedPresentations (scrambledBaseSource actualSecondCompatibleCapture)
      fixedCaptureSeed twoValidPresentations noFixturePayload
      both_different_presentations_are_certified_in_the_same_original_assignment
      noFixturePayload_ok 1 sharedFreeRowsQuery = some .refuted ∧
    answerFromCertifiedPresentations (scrambledBaseSource actualSecondCompatibleCapture)
      fixedCaptureSeed twoValidPresentations.reverse noFixturePayload
      (fun e mem => both_different_presentations_are_certified_in_the_same_original_assignment e
        (List.mem_reverse.mp mem)) noFixturePayload_ok 1 sharedFreeRowsQuery = some .refuted := by decide

theorem the_first_certified_presentation_can_change_list_order_but_not_the_actual_source_support :
    (findCertifiedBindingPresentation twoValidPresentations noFixturePayload
      both_different_presentations_are_certified_in_the_same_original_assignment
      noFixturePayload_ok realCapture).map (·.rows) =
      some ([firstMarker,secondMarker],[secondMarker]) ∧
    (findCertifiedBindingPresentation twoValidPresentations.reverse noFixturePayload
      (fun e mem => both_different_presentations_are_certified_in_the_same_original_assignment e
        (List.mem_reverse.mp mem)) noFixturePayload_ok realCapture).map (·.rows) =
      some ([secondMarker,firstMarker,secondMarker],[secondMarker,secondMarker]) := ⟨rfl,rfl⟩

end Yulang.G21OriginalKind535.FixedEffect545
