import Yulang.GeneralDeclarativeI65I74SourceSupplyAdapters502
import Yulang.GeneralDeclarativeI65I74G06PairedOwnerFixture501

set_option maxHeartbeats 6000000

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open G06Scope498
open G06Scope498.Fixture500
open CandidateTape485 (OriginalRosterCell485)
open CommonRoleOutermostResolver (All₂)

private def mixedSourceLedger502 : SourceLedger502 (example500 .none) :=
  let exact := paired_independent_completion_is_exact_regardless_of_release_order_duplicates_or_unknown_owners501
    true true [77,88] (by decide) (by decide)
  ⟨pairedCompletion501 true true,pairedSupport501 true true,pairedTable501 [77,88],
    [site500 .none],exact.1,exact.2.1,exact.2.2⟩

private theorem mixedSiteHasRealSourceCorrelation502 :
    G06CorrelatedRead498 (site500 .none) := by
  have permissions : mixedSourceLedger502.allowed (site500 .none) := List.mem_cons_self
  exact (original_g06_correlation_has_its_own_exact_finite_nat_reader499 mixedSourceLedger502.allowed).1
    _ packet500.localData permissions (by decide +kernel)

theorem real_mixed_record_and_native_source_has_independent_G05_rigid_match502 :
    LocalVerdict502 mixedSourceLedger502 (site500 .none).index
      (site500 .none).frame.ordinal (site500 .none).frame.decl .rigidMatch := by
  let site := site500 .none
  exact ⟨site.original,site.frame.input,mixedSiteHasRealSourceCorrelation502.2.1⟩

theorem the_mixed_G05_match_is_interpreted_in_any_retained_fit_without_a_mismatch_oracle502
    (m : I72.Model) (fit : FitsFull (example500 .none).state m) :
    LocalModelEvidence502 mixedSourceLedger502 m (site500 .none).index
      (site500 .none).frame.ordinal (site500 .none).frame.decl .rigidMatch := by
  obtain ⟨roster,cap,heads⟩ := real_mixed_record_and_native_source_has_independent_G05_rigid_match502
  exact ⟨roster,cap,GeneralDeclarativeI65.deep_heads_sound heads m fit.1⟩

#print axioms real_mixed_record_and_native_source_has_independent_G05_rigid_match502
#print axioms the_mixed_G05_match_is_interpreted_in_any_retained_fit_without_a_mismatch_oracle502

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
