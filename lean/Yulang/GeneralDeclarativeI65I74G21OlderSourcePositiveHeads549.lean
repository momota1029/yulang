import Yulang.GeneralDeclarativeI65I74G21OlderArrowHeadsWithoutRows549
import Yulang.GeneralDeclarativeI65I74G21ReadPayloadFromOlderAndCurrent549

namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State Model)

def olderNamedHeads (decls : OlderBindingDeclarations) (lookup : Nat → Option GroundPayloadCode)
    (n : Nat) : Option (GroundPayloadCode × GroundPayloadCode) := do
  let t ← uniqueOlderBindingOrigin decls n
  readOlderArrowHeads lookup t

def oldHeadMismatchAt (decls : OlderBindingDeclarations) (older current : Nat → Option GroundPayloadCode)
    (k : CapturedArrow) : Bool :=
  match olderNamedHeads decls older k.valueName,
    readFrameGroundPayload current k.domain,readFrameGroundPayload current k.codomain with
  | some (i,o),some a,some b => decide (i ≠ a ∨ o ≠ b)
  | _,_,_ => false

theorem old_head_mismatch_needs_authorship_but_does_not_need_a_closed_effect_supply
    (s : State) (seed : Model) (old : AuthoredAssignment541) (decls : OlderBindingDeclarations)
    (older current : Nat → Option GroundPayloadCode)
    (origin : OlderBindingProvenance decls old seed.assignment)
    (olderOK : groundedValueFrame older old) (currentOK : groundedValueFrame current seed.assignment)
    (k : CapturedArrow) (a : k.before ∈ s.current.visible) (b : k.after ∈ s.current.visible)
    (indep : independentCapture k) (bad : oldHeadMismatchAt decls older current k = true) :
    ¬ ∃ m, ScopedFit s seed m := by
  unfold oldHeadMismatchAt at bad
  split at bad
  next i o x y oldHeads curI curO =>
    have diff := of_decide_eq_true bad
    unfold olderNamedHeads at oldHeads
    obtain ⟨t,written,read⟩ := Option.bind_eq_some_iff.mp oldHeads
    obtain ⟨r,u,ev⟩ :=
      older_arrow_head_codes_require_no_finiteness_assumption_on_the_original_effects older olderOK read
    have oldValue :=
      (origin _ (a_chosen_older_declaration_is_really_written_for_the_same_original_value_name decls k.valueName t written)).trans ev
    rintro ⟨m,fit⟩
    obtain ⟨eqI,eqO⟩ := actual_visible_pair_fit_forces_endpoint_agreement_even_with_arbitrary_fixed_effect_predicates
      s seed m k i o r u oldValue a b indep fit
    rcases diff with no|no
    · exact no (grounded_payload_codes_are_injective_in_the_original_type_syntax _ _
        (eqI.trans (certified_codes_for_written_variables_survive_original_row_replacement
          current currentOK (fun _ => rfl) k.domain x curI)))
    · exact no (grounded_payload_codes_are_injective_in_the_original_type_syntax _ _
        (eqO.trans (certified_codes_for_written_variables_survive_original_row_replacement
          current currentOK (fun _ => rfl) k.codomain y curO)))
  next => cases bad

def checkOriginalOlderEndpointObstruction (s : State) (seed : Model) (old : AuthoredAssignment541)
    (decls : OlderBindingDeclarations) (olderDepth currentDepth : Nat) : Option Bool := do
  let views ← recoverBalancedWrittenCaptures s.current.visible
  let ks ← readAnyPlaceCaptured views
  pure (ks.any (oldHeadMismatchAt decls (finiteCodesFromActualValues olderDepth old)
    (finiteCodesFromActualValues currentDepth seed.assignment)))

theorem a_positive_original_source_obstruction_without_a_row_table_excludes_all_actual_original_fits
    (s : State) (seed : Model) (old : AuthoredAssignment541) (decls : OlderBindingDeclarations)
    (origin : OlderBindingProvenance decls old seed.assignment) (od nd : Nat)
    (reported : checkOriginalOlderEndpointObstruction s seed old decls od nd = some true) :
    ¬ ∃ m, ScopedFit s seed m := by
  unfold checkOriginalOlderEndpointObstruction at reported
  obtain ⟨vs,regrouped,rest⟩ := Option.bind_eq_some_iff.mp reported
  obtain ⟨ks,read,verdict⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨expanded,independent⟩ :=
    the_shared_place_reader_keeps_every_written_pair_and_independent_type read
  have inOld := (balanced_source_recovery_preserves_the_exact_multiset_and_feeds_the_existing_parser regrouped).1
  obtain ⟨k,member,bad⟩ := List.any_eq_true.mp (Option.some.inj verdict)
  have before : k.before ∈ s.current.visible := by
    apply inOld.mem_iff.mpr
    rw [expanded]
    exact List.mem_flatMap.mpr ⟨k,member,List.Mem.head _⟩
  have after : k.after ∈ s.current.visible := by
    apply inOld.mem_iff.mpr
    rw [expanded]
    exact List.mem_flatMap.mpr ⟨k,member,List.Mem.tail _ (List.Mem.head _)⟩
  exact old_head_mismatch_needs_authorship_but_does_not_need_a_closed_effect_supply
    s seed old decls (finiteCodesFromActualValues od old) (finiteCodesFromActualValues nd seed.assignment)
    origin (finite_codes_read_directly_from_old_values_always_certify_the_original_value_frame od old)
    (finite_codes_read_directly_from_old_values_always_certify_the_original_value_frame nd seed.assignment)
    k before after (independent k member) bad

end Yulang.G21OriginalKind535.FixedEffect545
