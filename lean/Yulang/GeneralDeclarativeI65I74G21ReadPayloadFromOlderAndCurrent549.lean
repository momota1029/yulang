import Yulang.GeneralDeclarativeI65I74G21OriginalArrowProvenance549
import Yulang.GeneralDeclarativeI65I74G21ReadGroundCodeFromActualValue547
import Init.Omega

namespace Yulang.G21OriginalKind535.FixedEffect545
open Core.PresenceGeneration (TyTerm)
open CommonNominalFullCarrier (Ty)
open GeneralDeclarativeI65 (State Model)

theorem any_successful_actual_payload_read_has_met_its_code_depth
    (n : Nat) (t : Ty) (c : GroundPayloadCode) (read : readActualGroundCode n t = some c) :
    c.depth ≤ n := by
  induction n generalizing t c with
  | zero => cases read
  | succ n ih =>
    simp only [readActualGroundCode] at read
    split at read
    · cases Option.some.inj read
      simp [GroundPayloadCode.depth]
    · rename_i a b
      obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨y,hy,done⟩ := Option.bind_eq_some_iff.mp rest
      cases Option.some.inj done
      change 1 + max x.depth y.depth ≤ n+1
      have hx' := ih _ _ hx
      have hy' := ih _ _ hy
      have hxy := Nat.max_le.mpr ⟨hx',hy'⟩
      omega
    · cases read

theorem actual_payload_reads_are_unchanged_when_their_depth_budget_is_increased
    (n m : Nat) (t : Ty) (c : GroundPayloadCode)
    (more : n ≤ m) (read : readActualGroundCode n t = some c) :
    readActualGroundCode m t = some c := by
  have value := a_code_read_from_the_actual_carrier_has_exactly_that_type_representation n t c read
  rw [← value]
  exact every_supported_ground_code_can_be_read_back_at_sufficient_depth c m
    (Nat.le_trans (any_successful_actual_payload_read_has_met_its_code_depth n t c read) more)

theorem a_written_endpoint_read_from_unchanged_values_cannot_be_invalidated_by_more_depth
    (n m : Nat) (more : n ≤ m) (seed : AuthoredAssignment541)
    (t : TyTerm Nat) (c : GroundPayloadCode)
    (got : readFrameGroundPayload (finiteCodesFromActualValues n seed) t = some c) :
    readFrameGroundPayload (finiteCodesFromActualValues m seed) t = some c := by
  induction t generalizing c with
  | var k =>
    exact actual_payload_reads_are_unchanged_when_their_depth_budget_is_increased
      n m (seed k).1 c more got
  | base _ => exact got
  | pair a b ia ib =>
    change (do let x ← readFrameGroundPayload (finiteCodesFromActualValues n seed) a
               let y ← readFrameGroundPayload (finiteCodesFromActualValues n seed) b
               pure (.pair x y)) = some c at got
    obtain ⟨a',ha,rest⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨b',hb,done⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj done
    simp [readFrameGroundPayload,ia _ ha,ib _ hb]
  | _ => cases got

def olderOriginEvidenceNoPayloadTable (seed : Model) (decls : OlderBindingDeclarations)
    (old : AuthoredAssignment541) (oldRows : Nat → Option ResolvedEffectTree)
    (prov : OlderBindingProvenance decls old seed.assignment)
    (rowOK : OlderResolvedRowFrame oldRows old) (oldDepth currentDepth : Nat) :
    (k : CapturedArrow) → Option (LocalCaptureEvidence seed.assignment k) :=
  offerResolvedArrowBinding
    (bindingFromOlderOrigin decls (finiteCodesFromActualValues oldDepth old) oldRows)
    (finiteCodesFromActualValues currentDepth seed.assignment)
    (every_reified_binding_is_an_old_origin_for_the_unchanged_current_value
      decls (finiteCodesFromActualValues oldDepth old) oldRows prov
      (finite_codes_read_directly_from_old_values_always_certify_the_original_value_frame oldDepth old) rowOK)
    (finite_codes_read_directly_from_old_values_always_certify_the_original_value_frame currentDepth seed.assignment)

def answerOlderOriginWithoutPayloadTables (s : State) (seed : Model)
    (decls : OlderBindingDeclarations) (old : AuthoredAssignment541)
    (oldRows : Nat → Option ResolvedEffectTree)
    (prov : OlderBindingProvenance decls old seed.assignment)
    (rowOK : OlderResolvedRowFrame oldRows old) (oldDepth currentDepth queryDepth : Nat) (q : SourceQuery) :
    Option Answer :=
  answerOriginalWithBalancedLocalEvidence s seed
    (olderOriginEvidenceNoPayloadTable seed decls old oldRows prov rowOK oldDepth currentDepth)
    queryDepth q

end Yulang.G21OriginalKind535.FixedEffect545
