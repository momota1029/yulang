import Yulang.GeneralDeclarativeI65I74G21OneKnownEndpointMismatch549
import Yulang.GeneralDeclarativeI65I74G21OlderSourcePositiveHeads549

namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State Model)
open CommonNominalFullCarrier (Ty)

def olderNamedEndpointCode (side : KnownEndpointSide) (decls : OlderBindingDeclarations)
    (lookup : Nat → Option GroundPayloadCode) (n : Nat) : Option GroundPayloadCode := do
  let t ← uniqueOlderBindingOrigin decls n
  readOneOlderArrowEndpoint side lookup t

def oneKnownEndpointMismatch (side : KnownEndpointSide) (decls : OlderBindingDeclarations)
    (older current : Nat → Option GroundPayloadCode) (k : CapturedArrow) : Bool :=
  match olderNamedEndpointCode side decls older k.valueName,
      readFrameGroundPayload current (side.written k) with
  | some historical,some written => decide (historical ≠ written)
  | _,_ => false

theorem one_known_original_endpoint_mismatch_is_sound_without_the_other_endpoint_or_rows
    (s : State) (seed : Model) (old : AuthoredAssignment541) (decls : OlderBindingDeclarations)
    (older current : Nat → Option GroundPayloadCode)
    (origin : OlderBindingProvenance decls old seed.assignment)
    (olderOK : groundedValueFrame older old) (currentOK : groundedValueFrame current seed.assignment)
    (side : KnownEndpointSide) (k : CapturedArrow) (a : k.before ∈ s.current.visible) (b : k.after ∈ s.current.visible)
    (free : valueHasNoWrittenRowVariables543 (side.written k) = true)
    (bad : oneKnownEndpointMismatch side decls older current k = true) :
    ¬ ∃ m, ScopedFit s seed m := by
  unfold oneKnownEndpointMismatch at bad
  split at bad
  next x y fromOld fromCurrent =>
    have diff := of_decide_eq_true bad
    unfold olderNamedEndpointCode at fromOld
    obtain ⟨t,written,read⟩ := Option.bind_eq_some_iff.mp fromOld
    obtain ⟨i,o,r,u,arrow,code⟩ :=
      a_single_readable_older_endpoint_ignores_the_finite_representability_of_the_other_endpoint
        side older olderOK read
    have val :=
      (origin _ (a_chosen_older_declaration_is_really_written_for_the_same_original_value_name decls k.valueName t written)).trans arrow
    rintro ⟨m,fit⟩
    have eq := every_original_fit_requires_each_readable_fixed_endpoint_to_match_separately
      s seed m k side i o r u val a b free fit
    have cur := certified_codes_for_written_variables_survive_original_row_replacement current currentOK
      (fun _ => rfl) (side.written k) y fromCurrent
    exact diff (grounded_payload_codes_are_injective_in_the_original_type_syntax _ _ (code.trans (eq.trans cur)))
  next => cases bad

def checkOriginalOneKnownEndpointObstruction (s : State) (seed : Model) (old : AuthoredAssignment541)
    (decls : OlderBindingDeclarations) (olderDepth currentDepth : Nat) : Option Bool := do
  let views ← recoverBalancedWrittenCaptures s.current.visible
  let ks ← readAnyPlaceCaptured views
  let ol := finiteCodesFromActualValues olderDepth old
  let nl := finiteCodesFromActualValues currentDepth seed.assignment
  pure (ks.any (fun k => oneKnownEndpointMismatch .input decls ol nl k ||
    oneKnownEndpointMismatch .output decls ol nl k))

theorem checking_either_known_endpoint_finds_only_real_obstructions_in_the_original_visible_views
    (s : State) (seed : Model) (old : AuthoredAssignment541) (decls : OlderBindingDeclarations)
    (origin : OlderBindingProvenance decls old seed.assignment) (od nd : Nat)
    (reported : checkOriginalOneKnownEndpointObstruction s seed old decls od nd = some true) :
    ¬ ∃ m, ScopedFit s seed m := by
  unfold checkOriginalOneKnownEndpointObstruction at reported
  obtain ⟨vs,gathered,rest⟩ := Option.bind_eq_some_iff.mp reported
  obtain ⟨ks,read,verdict⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨expanded,independent⟩ :=
    the_shared_place_reader_keeps_every_written_pair_and_independent_type read
  have inOld := (balanced_source_recovery_preserves_the_exact_multiset_and_feeds_the_existing_parser gathered).1
  obtain ⟨k,member,bad⟩ := List.any_eq_true.mp (Option.some.inj verdict)
  have left : k.before ∈ s.current.visible := by
    apply inOld.mem_iff.mpr
    rw [expanded]
    exact List.mem_flatMap.mpr ⟨k,member,List.Mem.head _⟩
  have right : k.after ∈ s.current.visible := by
    apply inOld.mem_iff.mpr
    rw [expanded]
    exact List.mem_flatMap.mpr ⟨k,member,List.Mem.tail _ (List.Mem.head _)⟩
  have doSide (side : KnownEndpointSide)
      (free : valueHasNoWrittenRowVariables543 (side.written k) = true)
      (clash : oneKnownEndpointMismatch side decls (finiteCodesFromActualValues od old)
        (finiteCodesFromActualValues nd seed.assignment) k = true) :=
    one_known_original_endpoint_mismatch_is_sound_without_the_other_endpoint_or_rows
      s seed old decls (finiteCodesFromActualValues od old) (finiteCodesFromActualValues nd seed.assignment)
      origin (finite_codes_read_directly_from_old_values_always_certify_the_original_value_frame od old)
      (finite_codes_read_directly_from_old_values_always_certify_the_original_value_frame nd seed.assignment)
      side k left right free clash
  have choices : oneKnownEndpointMismatch .input decls (finiteCodesFromActualValues od old)
      (finiteCodesFromActualValues nd seed.assignment) k = true ∨
    oneKnownEndpointMismatch .output decls (finiteCodesFromActualValues od old)
      (finiteCodesFromActualValues nd seed.assignment) k = true := by simpa only [Bool.or_eq_true] using bad
  rcases choices with h|h
  · exact doSide .input (independent k member).1 h
  · exact doSide .output (independent k member).2 h

end Yulang.G21OriginalKind535.FixedEffect545
