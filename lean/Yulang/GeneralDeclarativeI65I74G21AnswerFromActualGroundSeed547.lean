import Yulang.GeneralDeclarativeI65I74G21ReadGroundCodeFromActualValue547
import Yulang.GeneralDeclarativeI65I74G21ActualFrameVariableGroundAnswer547

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State Model Fits)
open Yulang.G21OriginalKind535.SharedPlace546

def answerFromActualGroundSeed (s : State) (seed : Model) (depth : Nat)
    (table : List (List Common.Occurrence)) (q : SourceQuery) : Option Answer :=
  answerFrameGroundSharedPlaces s (finiteCodesFromActualValues depth seed.assignment) table q

theorem an_actual_seed_needs_no_separately_supplied_ground_type_oracle
    {s : State} {seed : Model} {ks : List CapturedArrow} {cs kept}
    (read : sharedBundleFrameData s = some (ks,cs,kept))
    (depth : Nat) (table : List (List Common.Occurrence)) (q : SourceQuery)
    (cap : knownCapturedEffects seed.assignment (supportRows table) 0 ks)
    (seedOk : Fits (retainedValueSeedFrame543 s kept) seed)
    (resolves : frameGroundSlotComparison (finiteCodesFromActualValues depth seed.assignment) table 0 ks ≠ .unknown) :
    (answerFromActualGroundSeed s seed depth table q = some .noModel ↔ ¬ ∃ m, ScopedFit s seed m) ∧
    (answerFromActualGroundSeed s seed depth table q = some .implied ↔ (∃ m, ScopedFit s seed m) ∧
       ∀ m, ScopedFit s seed m → sourceQueryHolds q m) ∧
    (answerFromActualGroundSeed s seed depth table q = some .refuted ↔
       ∃ m, ScopedFit s seed m ∧ ¬ sourceQueryHolds q m) :=
  an_exact_seed_variable_lookup_extends_the_actual_fixed_row_answer read _
    (finite_codes_read_directly_from_old_values_always_certify_the_original_value_frame depth seed.assignment)
    table q cap seedOk resolves

theorem reading_the_actual_seed_recovers_the_original_refutation_without_a_type_code_argument :
    answerFromActualGroundSeed (samePlaceSource actualNonliteralCapture) actualFrameGroundSeed 1
      compatibleSharedTable sharedFreeRowsQuery = some .refuted ∧
    ∃ m, ScopedFit (samePlaceSource actualNonliteralCapture) actualFrameGroundSeed m ∧
      ¬ sourceQueryHolds sharedFreeRowsQuery m :=
  ⟨by decide,a_written_input_type_variable_can_use_one_certified_old_value_without_assigning_a_new_value.2⟩

theorem too_shallow_an_actual_type_read_does_not_claim_that_the_model_is_impossible :
    answerFromActualGroundSeed (samePlaceSource actualNonliteralCapture) actualFrameGroundSeed 0
      compatibleSharedTable sharedFreeRowsQuery = none := rfl

end Yulang.G21OriginalKind535.FixedEffect545
