import Yulang.GeneralDeclarativeI65I74G21OriginalArrowProvenance549
import Yulang.GeneralDeclarativeI65I74G21ActualTwoResolvedBindings549

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 9500000
namespace Yulang.G21OriginalKind535.FixedEffect545
open Core.PresenceGeneration (TyTerm)
open Yulang.G21OriginalKind535.Actual.Cyclic537

def oldFixtureRows : Nat → Option ResolvedEffectTree
  | 5 => some (.occurrence firstMarker)
  | 13 => some (.occurrence secondMarker)
  | 7 => some (.occurrence secondMarker)
  | 19 => some (.occurrence firstMarker)
  | 27 => some (.occurrence thirdMarker)
  | _ => none

def oldFixtureAssignment : AuthoredAssignment541 := fun n =>
  ((originalBundleSeed.assignment n).1,
    match oldFixtureRows n with
    | some t => t.row
    | none => Common.rowEmpty)

theorem the_old_fixture_rows_are_closed_within_the_previous_frame :
    OlderResolvedRowFrame oldFixtureRows oldFixtureAssignment := by
  intro n t got
  constructor
  · show (match oldFixtureRows n with | some v => v.row | none => Common.rowEmpty) = t.row
    rw [got]
  · unfold oldFixtureRows at got
    split at got <;> first | (cases Option.some.inj got; exact .occurrence _) | (cases got)

theorem no_fixture_payload_in_old_origin :
    groundedValueFrame noFixturePayload oldFixtureAssignment := by
  intro _ _ h
  cases h

def realFirstOlderArrow : TyTerm Nat :=
  .arrow (.base .int) (.join (.var 5) (.var 13)) (.base .int) (.join (.empty) (.var 7))

def realSecondOlderArrow : TyTerm Nat :=
  .arrow (.base .int) (.var 19) (.base .int) (.var 27)

def olderFixtureDeclarations : OlderBindingDeclarations :=
  [(43,realSecondOlderArrow),(42,realFirstOlderArrow)]

theorem older_written_arrow_rows_are_not_the_current_open_rows_even_at_the_same_number :
    (oldFixtureAssignment 7).2 secondMarker ∧ ¬ (originalBundleSeed.assignment 7).2 secondMarker := by
  refine ⟨WrittenEffectOccurrence.leaf _,?_⟩
  change False → False
  exact id

theorem older_fixture_arrows_describe_the_same_actual_fixed_values_without_writing_current_rows :
    OlderBindingProvenance olderFixtureDeclarations oldFixtureAssignment originalBundleSeed.assignment := by
  intro entry h
  simp only [olderFixtureDeclarations,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · change (originalBundleSeed.assignment 43).1 = realSecondOlderArrow.eval CommonNominalFullCarrier.model oldFixtureAssignment
    let b := secondResolvedCaptureBinding
    have read : readOlderResolvedArrow noFixturePayload oldFixtureRows realSecondOlderArrow = some
        ⟨.base .int,.base .int,.occurrence firstMarker,.occurrence thirdMarker⟩ := rfl
    have val := (an_older_written_arrow_is_reified_only_with_its_original_meaning_and_both_rows_closed
      noFixturePayload oldFixtureRows no_fixture_payload_in_old_origin
      the_old_fixture_rows_are_closed_within_the_previous_frame read).1
    have actual : (originalBundleSeed.assignment 43).1 = b.meaning :=
      the_two_closed_binding_records_match_the_two_distinct_original_fixed_values _ (List.Mem.head _)
    rw [val,actual]
    have x : b.outgoing.row = (fun o => o ∈ [thirdMarker]) :=
      (the_collected_effect_row_is_the_independent_written_occurrence_predicate rfl).symm
    have y : (ResolvedEffectTree.occurrence thirdMarker).row = (fun o => o ∈ [thirdMarker]) :=
      (the_collected_effect_row_is_the_independent_written_occurrence_predicate rfl).symm
    unfold ResolvedArrowBinding.meaning
    change CommonNominalFullCarrier.arrow _ _ _ b.outgoing.row =
      CommonNominalFullCarrier.arrow _ _ _ (ResolvedEffectTree.occurrence thirdMarker).row
    rw [x,y]
    rfl
  · change (originalBundleSeed.assignment 42).1 = realFirstOlderArrow.eval CommonNominalFullCarrier.model oldFixtureAssignment
    let b := actualResolvedCaptureBinding
    let incoming : ResolvedEffectTree := .union (.occurrence firstMarker) (.occurrence secondMarker)
    let outgoing : ResolvedEffectTree := .union .nil (.occurrence secondMarker)
    have read : readOlderResolvedArrow noFixturePayload oldFixtureRows realFirstOlderArrow = some
        ⟨.base .int,.base .int,incoming,outgoing⟩ := rfl
    have val := (an_older_written_arrow_is_reified_only_with_its_original_meaning_and_both_rows_closed
      noFixturePayload oldFixtureRows no_fixture_payload_in_old_origin
      the_old_fixture_rows_are_closed_within_the_previous_frame read).1
    have actual : (originalBundleSeed.assignment 42).1 = b.meaning :=
      the_two_closed_binding_records_match_the_two_distinct_original_fixed_values _
        (List.Mem.tail _ (List.Mem.head _))
    rw [val,actual]
    have i : b.incoming.row = (fun o => o ∈ [firstMarker,secondMarker]) :=
      (the_collected_effect_row_is_the_independent_written_occurrence_predicate rfl).symm
    have o : b.outgoing.row = (fun o => o ∈ [secondMarker]) :=
      (the_collected_effect_row_is_the_independent_written_occurrence_predicate rfl).symm
    have ii : incoming.row = (fun o => o ∈ [firstMarker,secondMarker]) :=
      (the_collected_effect_row_is_the_independent_written_occurrence_predicate rfl).symm
    have oo : outgoing.row = (fun o => o ∈ [secondMarker]) :=
      (the_collected_effect_row_is_the_independent_written_occurrence_predicate rfl).symm
    unfold ResolvedArrowBinding.meaning
    change CommonNominalFullCarrier.arrow _ b.incoming.row _ b.outgoing.row =
      CommonNominalFullCarrier.arrow _ incoming.row _ outgoing.row
    rw [i,o,ii,oo]
    rfl

theorem the_original_source_is_checked_from_its_older_authored_arrow_data_alone :
    answerWithOlderArrowOrigin (scrambledBaseSource secondRealCapture) originalBundleSeed olderFixtureDeclarations
      oldFixtureAssignment noFixturePayload noFixturePayload oldFixtureRows
      older_fixture_arrows_describe_the_same_actual_fixed_values_without_writing_current_rows
      no_fixture_payload_in_old_origin noFixturePayload_bundle_ok
      the_old_fixture_rows_are_closed_within_the_previous_frame 1 (.var 27,.var 7) = some .refuted := by decide

end Yulang.G21OriginalKind535.FixedEffect545
