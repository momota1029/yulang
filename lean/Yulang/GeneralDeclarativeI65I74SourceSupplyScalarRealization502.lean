import Yulang.GeneralDeclarativeI65I74SourceSupplyExactScalarClash502
import Yulang.GeneralDeclarativeI65I74SourceSupplySignedReplay502

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502.ScalarFixture502
open OpenTail414.SpecX4 (fullStrProblem494 realStrModel494 real_str_point_model_fits494)
open G06Scope498

/-- A real finite source stage has nonempty permission and positive
mismatch, not just separate vacuous providers. The universal SourceSupply
for arbitrary original problems is deliberately not concluded. -/
theorem actual_scalar_stage_realizes_the_three_parts_of_source_supply502 (released : Bool) :
    SourceCertificates502 (strLedger502 released) ∧ SourceModelSound502 (strLedger502 released) := by
  refine ⟨⟨?_,?_,?_⟩,this_nonempty_original_source_ledger_has_the_whole_model_part502 released⟩
  · obtain ⟨emit,replays⟩ := the_existing_scoped_G04_replay_fills_the_signed_supply_both_ways502
    exact ⟨emit,fun n gd pos rel basis event =>
      replays n fullStrProblem494 gd pos rel basis event⟩
  · exact ⟨actualCandidateWire502 released,scalar_stage_has_real_exact_G05_decoder_in_both_completion_states502 released⟩
  · have exactClash := (actual_scalar_stage_has_all_three_exact_G06_inputs_before_and_after_release502 released).2.2.1
    exact ⟨actualClashWire502 released,fun key token yes => (exactClash key).mpr ⟨token,yes⟩,
      fun key => (exactClash key).mp⟩

theorem source_supply_scalar_realization_has_an_actually_readable_conflict_and_a_fitting_model502 :
    SourceCertificates502 (strLedger502 true) ∧ SourceModelSound502 (strLedger502 true) ∧
    (strLedger502 true).allowed strSite502 ∧ KnownClash502 (strLedger502 true) strKey502 ∧
    FitsFull fullStrProblem494.state realStrModel494 ∧
    G06OriginalModelEvidence498 realStrModel494 (strLedger502 true).allowed (.positiveMismatch strKey502) := by
  obtain ⟨receipts,modelProof⟩ := actual_scalar_stage_realizes_the_three_parts_of_source_supply502 true
  exact ⟨receipts,modelProof,List.mem_cons_self,
    real_released_scalar_field_is_a_positive_independent_source_clash502,
    (fits_iff_fitsFull_liftState _ _).mp real_str_point_model_fits494,
    the_exact_scalar_inputs_deliver_actual_G06_evidence_in_each_old_fit502 _ real_str_point_model_fits494⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502.ScalarFixture502
