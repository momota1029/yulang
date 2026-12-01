import Yulang.GeneralDeclarativeI65I74OriginalAvailabilityEntry507
import Yulang.GeneralDeclarativeI65I74G06MixedFrameFixture500

set_option maxHeartbeats 50000000

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498.AvailabilityAudit507
open Fixture500
open OpenTail414.SpecX4 (tripletReportTable496)

def generatedAt500 (alter : Perturbation500) (released ready : Bool) (src : List Nat) :
    Option G06FiniteWitness498 :=
  findOldAvailabilityWitness507 (example500 alter)
    (tripletReportTable496 (if released then [77] else [])) (receipt500 alter) (site500 alter).key ready src

theorem both_old_readiness_routes_generate_an_actual_c500_receipt507 :
    (generatedAt500 .none true true [8,1,1]).isSome = true ∧
    (generatedAt500 .none false false [8,1,1]).isSome = true := by decide +kernel

theorem opposite_release_polarities_and_incorrect_source_receipts_fail507 :
    (generatedAt500 .none true false [8,1,1]).isSome = false ∧
    (generatedAt500 .none false true [8,1,1]).isSome = false ∧
    (generatedAt500 .none true true [8,1,0]).isSome = false ∧
    (generatedAt500 .bind true true [8,1,1]).isSome = false := by decide +kernel

theorem producer_uses_the_old_location_and_does_not_substitute_a_nearby_binder507 :
    (findCorrelationAtOriginalLocation507 (example500 .none) (frame500 .none) originalSixth498).isSome = true ∧
    (findCorrelationAtOriginalLocation507 (example500 .none) (frame500 .none) ⟨0,0,14,1,0⟩).isSome = false ∧
    (findCorrelationAtOriginalLocation507 (example500 .none) (frame500 .none) ⟨1,0,8,1,1⟩).isSome = false := by
  decide +kernel

theorem generated_c500_certificate_is_accepted_by_unchanged_concrete_entry507 :
    ∃ w, generatedAt500 .none true true [8,1,1] = some w ∧ w.original = [8,1,1] ∧
      checkG06ConcreteEnvelope499 (example500 .none) (tripletReportTable496 [77])
        (receipt500 .none) (fun _ _ => false) (.inr (.ready (site500 .none).key)) (.inr w) = true := by
  obtain ⟨w,found⟩ := Option.isSome_iff_exists.mp both_old_readiness_routes_generate_an_actual_c500_receipt507.1
  exact ⟨w,found,returned_availability_witness_works_for_every_conflict_callback507
    _ _ _ _ _ _ found _⟩

#print axioms generated_named_witness_retains_receipt_and_passes_old_check507
#print axioms generated_named_witness_exactly_replaces_supplied_local_data507
#print axioms original_location_has_a_token_exactly_when_its_own_site_is_correlated507
#print axioms old_envelope_named_lane_expands_with_unchanged_priority507
#print axioms named_availability_witness_search_is_exact_for_the_unchanged_envelope507
#print axioms returned_availability_witness_works_for_every_conflict_callback507
#print axioms both_old_readiness_routes_generate_an_actual_c500_receipt507
#print axioms opposite_release_polarities_and_incorrect_source_receipts_fail507
#print axioms producer_uses_the_old_location_and_does_not_substitute_a_nearby_binder507
#print axioms generated_c500_certificate_is_accepted_by_unchanged_concrete_entry507

end Yulang.GeneralDeclarativeI65.I72.G06Scope498.AvailabilityAudit507
