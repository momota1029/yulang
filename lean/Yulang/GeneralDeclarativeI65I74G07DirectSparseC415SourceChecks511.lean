import Yulang.GeneralDeclarativeI65I74G07DirectSparseC415Replay511
import Yulang.GeneralDeclarativeI65I74G07SparseC415ReplayFixture511

set_option maxHeartbeats 18000000

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open ClosedResidual415 (ClosedWire VerifiedClosed replayClosed415)

theorem direct_sparse_C415_transport_preserves_every_old_report_or_rejection511
    (p : Problem) (old : ClosedWire) :
    (compressC415Escapes511 p old).bind (replaySparseC415Direct511 p) =
      replayClosed415 p old := by
  have same : replaySparseC415Direct511 p = replaySparseC415ByExpansion511 p :=
    funext (direct_sparse_replay_never_changes_any_legacy_result511 p)
  rw [same]
  exact compact_packet_roundtrip_preserves_the_exact_old_C415_replay_result511 p old

theorem directly_replayed_computed_sparse_C415_is_exactly_historical_source_scope511
    (p : Problem) (v : VerifiedClosed p) :
    (∃ w, computeCompactSparseC415Packet511 p = some w ∧
        replaySparseC415Direct511 p w = some v) ↔
      ∃ w, replayClosed415 p w = some v := by
  simp only [direct_sparse_replay_never_changes_any_legacy_result511]
  exact computation_of_sparse_C415_can_reuse_every_previously_verified_source_object511 p v

namespace LegacyFixture511

theorem the_real_authored_C415_fixture_passes_four_sparse_gates_directly511 :
    ((computeCompactSparseC415Packet511 originalProblem511).bind
        (replaySparseC415Direct511 originalProblem511)).isSome = true := by decide +kernel

theorem four_sparse_checks_do_not_rescue_an_altered_original_parent_ordinal511 :
    ((computeCompactSparseC415Packet511 originalProblem511).bind fun w =>
      replaySparseC415Direct511 originalProblem511 {w with parentOrdinal := w.childOrdinal}).isSome = false :=
  by decide +kernel

end LegacyFixture511
end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
