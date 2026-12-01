import Yulang.GeneralDeclarativeI65I74G07TrimmedRankGraphMeaning512
import Yulang.GeneralDeclarativeI65I74G07ActualSupportGrowth512

set_option maxHeartbeats 24000000

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)

def computeTrimmedOriginalC415Packet512 (p : Problem) : Option CompactSparseC415Packet511 := do
  let v ← discoverOldClosedSelection511 p
  let rows ← computeHistoricalC415RowAddresses511 p v.rows
  let s := p.state.core.current.ordinary
  let data := buildMaterializedOriginalTables512 (trimmableGraphRelationships512 s) v.rows.root
  let table := data.read
  let root ← deriveUsingOriginalTables512 s table v.rows.root
  let integer ← deriveUsingOriginalTables512 s table v.rows.intSlot
  let residual ← deriveUsingOriginalTables512 s table v.rows.residual
  let string ← deriveUsingOriginalTables512 s table v.rows.strSlot
  let w : CompactSparseC415Packet511 :=
    ⟨rows,v.parent.candidate.ordinal,v.child.candidate.ordinal,root,integer,residual,string⟩
  if (replaySparseC415Direct511 p w).isSome then some w else none

theorem trimming_only_reflexive_graph_rows_returns_the_entire_same_original_packet512 (p : Problem) :
    computeTrimmedOriginalC415Packet512 p = computeMaterializedOriginalC415Packet512 p := by
  simp only [computeTrimmedOriginalC415Packet512,computeMaterializedOriginalC415Packet512,
    lifting_trimmed_tables_keeps_the_whole_wire_because_name_order_is_still_original512]

theorem trimming_the_auxiliary_graph_preserves_every_prior_historical_replay_success_or_rejection512
    (p : Problem) :
    (computeTrimmedOriginalC415Packet512 p).bind (replaySparseC415Direct511 p) =
      replayComputedDenseC415512 p := by
  rw [trimming_only_reflexive_graph_rows_returns_the_entire_same_original_packet512,
    materialized_original_producer_is_exactly_the_shared_C415_producer512]
  exact replay_after_one_original_graph_returns_the_exact_same_verified_source_object512 p

namespace LegacyFixture511

def trimmedOnGrowingSupport512 (n : Nat) : Option (List (Nat × Nat)) :=
  (growingActualSupportProblem512 n).bind fun p =>
    (computeTrimmedOriginalC415Packet512 p).map sparseC415Widths512

theorem trimmed_graph_still_serializes_all_original_names_in_the_old_rank_packet512 :
    (trimmedOnGrowingSupport512 8).map (List.map Prod.fst) = some [13,13,13,13] := by decide +kernel

theorem trimmed_packet_widths_match_the_old_materialized_widths_for_every_support_size512 (n : Nat) :
    trimmedOnGrowingSupport512 n = materializedOnGrowingSupport512 n := by
  simp only [trimmedOnGrowingSupport512,materializedOnGrowingSupport512,
    trimming_only_reflexive_graph_rows_returns_the_entire_same_original_packet512]

end LegacyFixture511
end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
