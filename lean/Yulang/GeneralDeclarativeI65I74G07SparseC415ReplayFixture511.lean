import Yulang.GeneralDeclarativeI65I74G07CompactSparseC415Packet511
import Yulang.GeneralDeclarativeI65I74G07C415SourceFixture511

set_option maxHeartbeats 18000000

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
namespace LegacyFixture511

open ClosedResidual415 (replayClosed415)

def sparseReplaySizes511 : Option (List (Nat × Nat)) :=
  (computeCompactSparseC415Packet511 originalProblem511).map fun w =>
    [w.rootEscape,w.intEscape,w.childEscape,w.strEscape].map fun s =>
      (s.entries.length,s.palette.length)

theorem real_closed_source_produces_four_sparse_escape_certificates511 :
    (computeCompactSparseC415Packet511 originalProblem511).isSome = true := by decide +kernel

theorem actual_computed_sparse_wire_replays_the_old_closed_source511 :
    ((computeCompactSparseC415Packet511 originalProblem511).bind
       (replaySparseC415ByExpansion511 originalProblem511)).isSome = true := by decide +kernel

theorem original_fixture_keeps_its_exact_old_result_after_sparse_roundtrip511 :
    ((compressC415Escapes511 originalProblem511 wire).bind (replaySparseC415ByExpansion511 originalProblem511)) =
      replayClosed415 originalProblem511 wire :=
  compact_packet_roundtrip_preserves_the_exact_old_C415_replay_result511 originalProblem511 wire

end LegacyFixture511
end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
