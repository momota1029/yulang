import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RoutedLegacyBytes611
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5ClaimCache618

/-! Positionwise connection to the original byte gate. Observation of
the two verdicts is not a new form of acceptance; the exact physical and
legacy propositions retain their own meaning. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Batch617.ClaimCache618
open SurfaceA2Goal594 S1 S1.File596 Packet609 Canonical610 Batch617 RosterShare616

def oneClaim (b : ByteArray) (p : Proposed) : Bool × Bool :=
  let (q,r,w) := p
  (physicalSourceRoster616 b q r w, legacySourceRoster616 b q r w)

theorem combined_claim_cache_keeps_the_original_pair_for_every_claim
    (b : ByteArray) (claims : List Proposed) :
    combinedClaimCache b claims = claims.map (oneClaim b) := by
  rw [combined_claim_cache_is_exactly_the_ordered_pair_of_old_maps,
    batch_physical_claims_keep_every_original_verdict_in_order,
    batch_legacy_claims_keep_every_original_verdict_in_order]
  induction claims with
  | nil => rfl
  | cons h t ih =>
    rcases h with ⟨q,r,w⟩
    simp [oneClaim, ih]

theorem combined_claim_at_each_ordered_position_is_exact
    (b : ByteArray) (claims : List Proposed) (k : Nat) :
    (combinedClaimCache b claims)[k]? = (claims[k]?).map (oneClaim b) := by
  rw [combined_claim_cache_keeps_the_original_pair_for_every_claim,List.getElem?_map]

theorem physical_projection_keeps_complete_own_wire
    {b : ByteArray} {claims : List Proposed} {k q : Nat} {r : Report} {w : I116.FileWire}
    (written : claims[k]? = some (q,r,w)) :
    ((combinedClaimCache b claims)[k]?).map Prod.fst = some true ↔
      ∃ f c p, AuthoredFile b f ∧ CallAt f q c ∧ lowerOriginalPacket b q = some p ∧
        ExactPhysicalFileEvidence b f q c p r w := by
  rw [←List.getElem?_map, (combined_claim_cache_preserves_each_own_physical_and_legacy_verdict b claims).1]
  exact batch_physical_position_recovers_its_own_written_file_and_complete_wire written

theorem legacy_projection_keeps_frozen_own_evidence
    {b : ByteArray} {claims : List Proposed} {k q : Nat} {r : Report} {w : I116.FileWire}
    (written : claims[k]? = some (q,r,w)) :
    ((combinedClaimCache b claims)[k]?).map Prod.snd = some true ↔
      ∃ f c p, AuthoredFile b f ∧ CallAt f q c ∧ lowerOriginalPacket b q = some p ∧
        I116.ExactFileEvidence f q c p r w := by
  rw [←List.getElem?_map, (combined_claim_cache_preserves_each_own_physical_and_legacy_verdict b claims).2]
  exact batch_legacy_position_recovers_its_own_written_file_and_frozen_evidence written

theorem only_the_claim_occupying_a_position_can_change_its_verdict
    (b : ByteArray) (left right : List Proposed) (k : Nat)
    (same : left[k]? = right[k]?) :
    (combinedClaimCache b left)[k]? = (combinedClaimCache b right)[k]? := by
  simp only [combined_claim_at_each_ordered_position_is_exact,same]


/-- A position with the legacy verdict alone certifies the original
call in the frozen sense and fails specifically at its reserved write
destinations, not at candidate selection or raw-origin validation. -/
theorem legacy_only_at_a_position_is_exactly_old_evidence_without_physical_slots
    {b : ByteArray} {claims : List Proposed} {k q : Nat} {r : Report} {w : I116.FileWire}
    (written : claims[k]? = some (q,r,w)) :
    (combinedClaimCache b claims)[k]? = some (false,true) ↔
      ∃ f c p, AuthoredFile b f ∧ CallAt f q c ∧ lowerOriginalPacket b q = some p ∧
        I116.ExactFileEvidence f q c p r w ∧ ¬ OriginalPhysicalWire b f q c w := by
  rw [combined_claim_at_each_ordered_position_is_exact,written]
  change some (oneClaim b (q,r,w)) = some (false,true) ↔ _
  rw [Option.some.injEq]
  simp only [oneClaim,Prod.mk.injEq]
  have hp : physicalSourceRoster616 b q r w = Routed611.checkPhysical b q r w :=
    Bool.eq_iff_iff.mpr
      (roster_physical_gate_recovers_authored_file_and_all_written_slots.trans
        Routed611.routed_physical_certification_recovers_authorship_and_physical_evidence.symm)
  have hl : legacySourceRoster616 b q r w = Routed611.checkLegacy b q r w :=
    Bool.eq_iff_iff.mpr
      (roster_legacy_gate_recovers_authored_file_and_frozen_legacy_evidence.trans
        Routed611.routed_legacy_certification_recovers_a_real_authored_call_from_untrusted_bytes.symm)
  rw [hp,hl,and_comm]
  exact Routed611.routed_split_decision_is_exactly_old_evidence_without_physical_reservation

theorem physical_at_a_position_implies_legacy_at_the_same_position
    {b : ByteArray} {claims : List Proposed} {k q : Nat} {r : Report} {w : I116.FileWire}
    (written : claims[k]? = some (q,r,w))
    (physical : ((combinedClaimCache b claims)[k]?).map Prod.fst = some true) :
    ((combinedClaimCache b claims)[k]?).map Prod.snd = some true := by
  obtain ⟨f,c,p,auth,call,lower,ev,_⟩ :=
    (physical_projection_keeps_complete_own_wire written).mp physical
  exact (legacy_projection_keeps_frozen_own_evidence written).mpr ⟨f,c,p,auth,call,lower,ev⟩

/-- Two real written outputs in the same authorized release are not a
vacuous case. The universal ordered result applies again when the same
positive claim occurs twice. -/
theorem genuine_original_release_admits_the_same_exact_claim_twice :
    ∃ r w, combinedClaimCache SurfaceA2Goal594.Actual.positive.text.toByteArray
      [(11,r,w),(11,r,w)] = [(true,true),(true,true)] := by
  let b := SurfaceA2Goal594.Actual.positive.text.toByteArray
  obtain ⟨r,w,h⟩ := roster_gate_keeps_real_original_one_and_two_write_acceptance.2
  change physicalSourceRoster616 b 11 r w = true at h
  obtain ⟨f,c,p,auth,call,lower,ev,_⟩ :=
    roster_physical_gate_recovers_authored_file_and_all_written_slots.mp h
  have old : legacySourceRoster616 b 11 r w = true :=
    roster_legacy_gate_recovers_authored_file_and_frozen_legacy_evidence.mpr ⟨f,c,p,auth,call,lower,ev⟩
  refine ⟨r,w,?_⟩
  change combinedClaimCache b [(11,r,w),(11,r,w)] = _
  rw [combined_claim_cache_keeps_the_original_pair_for_every_claim]
  simp [oneClaim,h,old]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Batch617.ClaimCache618
