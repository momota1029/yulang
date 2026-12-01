import Yulang.GeneralDeclarativeI65I74G07ActualNameC415Packet511
import Yulang.GeneralDeclarativeI65I74G07C415SourceFixture511

set_option maxHeartbeats 18000000

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.LegacyFixture511

theorem authored_c415_computes_and_replays_with_no_dense_certificate_intermediate511 :
    ((computeActualNameSparseC415Packet511 originalProblem511).bind
      (replaySparseC415Direct511 originalProblem511)).isSome = true := by decide +kernel

theorem actual_name_C415_producer_cannot_replay_a_wrong_literal_candidate511 :
    ((computeActualNameSparseC415Packet511 originalProblem511).bind fun w =>
      replaySparseC415Direct511 originalProblem511 {w with childOrdinal := w.parentOrdinal}).isSome = false :=
  by decide +kernel

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.LegacyFixture511
