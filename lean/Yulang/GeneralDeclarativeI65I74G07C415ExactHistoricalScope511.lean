import Yulang.GeneralDeclarativeI65I74G07C415RankCompatibility511
import Yulang.GeneralDeclarativeI65I74G07C410HybridRankFixture511

set_option maxHeartbeats 20000000

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem Result)
open ClosedResidual415 (ClosedWire replayClosed415)
open Check408 (matchesNoWrites_exact408)

def deriveHistoricallyCompatibleC415Report511 (p : Problem) : Option Result := do
  let found ← discoverOldClosedSelection511 p
  if historicalC415RankCompatible511 found then some (closedSourceReport511 found) else none

theorem reconstructed_historically_compatible_report_matches_exactly_the_old_C415_scope511
    (p : Problem) (r : Result) :
    deriveHistoricallyCompatibleC415Report511 p = some r ↔
    ∃ w : ClosedWire, ClosedResidual415.check p r (.closedRows w) = true := by
  constructor
  · intro direct
    unfold deriveHistoricallyCompatibleC415Report511 at direct
    obtain ⟨v,found,rest⟩ := Option.bind_eq_some_iff.mp direct
    by_cases good : historicalC415RankCompatible511 v = true
    · have same : r = closedSourceReport511 v := Option.some.inj (by simpa [good] using rest.symm)
      obtain ⟨w,checked⟩ := original_legacy_wire_is_reifiable_when_the_four_old_checks_pass511 found good
      refine ⟨w,?_⟩
      rw [same]
      simp [ClosedResidual415.check,checked,matchesNoWrites_exact408,closedSourceReport511,
        ClosedResidual415.exactReport]
    · simp [good] at rest
  · rintro ⟨w,accepted⟩
    obtain ⟨v,old,same⟩ := ClosedResidual415.checked_closed_rows_reflect_original415 p r w accepted
    obtain ⟨found,compatible⟩ :=
      (discovery_and_four_rank_checks_are_exactly_the_historical_C415_wire_scope511 p v).mp ⟨w,old⟩
    simp only [deriveHistoricallyCompatibleC415Report511,found,Bind.bind,Option.bind,compatible,ite_true,
      Option.some.injEq]
    exact same.symm

namespace LegacyFixture511

theorem source_only_strict_historical_scope_accepts_the_existing_c415_fixture511 :
    deriveHistoricallyCompatibleC415Report511 originalProblem511 = some report := by
  apply (reconstructed_historically_compatible_report_matches_exactly_the_old_C415_scope511 ..).mpr
  exact ⟨wire,by decide +kernel⟩

end LegacyFixture511
namespace HybridRankFixture511

theorem strict_historical_compatibility_keeps_a_raw_safe_rank_gap_out_of_the_old_scope511 :
    (deriveClosedSourceReport511 exactClosedCandidateWithRankGap511).isSome = true ∧
      (deriveHistoricallyCompatibleC415Report511 exactClosedCandidateWithRankGap511).isSome = false := by
  decide +kernel

end HybridRankFixture511
end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
