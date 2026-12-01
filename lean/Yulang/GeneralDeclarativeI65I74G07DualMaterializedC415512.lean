import Yulang.GeneralDeclarativeI65I74G07MaterializedC415Discovery512
import Yulang.GeneralDeclarativeI65I74G07TrimmedOriginalC415512

set_option maxHeartbeats 20000000

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open OpenTail414 (checkRawSiteCycle496)

def computeDualMaterializedC415Packet512 (p : Problem) : Option CompactSparseC415Packet511 := do
  let v ← discoverClosedWithMaterializedRawPairs512 p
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

theorem materializing_both_distinct_graphs_keeps_every_wire_and_every_rejection512 (p : Problem) :
    computeDualMaterializedC415Packet512 p = computeActualNameSparseC415Packet511 p := by
  have same : computeDualMaterializedC415Packet512 p = computeTrimmedOriginalC415Packet512 p := by
    simp only [computeDualMaterializedC415Packet512,computeTrimmedOriginalC415Packet512,
      exact_materialized_raw_discovery_returns_the_same_dependent_original_source512]
  exact same.trans ((trimming_only_reflexive_graph_rows_returns_the_entire_same_original_packet512 p).trans
    (materialized_original_producer_equals_the_entire_previous_sparse_wire512 p))

theorem materializing_the_original_raw_read_does_not_inherit_the_stricter_mixed_rejection512 :
    materializedOriginalRawSiteBitOn512 actualRegularRecordGap512
      (materializedOriginalRawAliasPairs512 actualRegularRecordGap512) 0 = false ∧
    cachedOriginalRankCycle512 actualRegularRecordGap512 0 = true := by decide +kernel

namespace LegacyFixture511

def dualOnGrowingSupport512 (n : Nat) : Option (List (Nat × Nat)) :=
  (growingActualSupportProblem512 n).bind fun p =>
    (computeDualMaterializedC415Packet512 p).map sparseC415Widths512

theorem dual_materialized_source_and_rank_reads_give_the_same_full_widths_on_growing_support512
    (n : Nat) : dualOnGrowingSupport512 n = sparseOnGrowingSupport512 n := by
  simp only [dualOnGrowingSupport512,sparseOnGrowingSupport512,
    materializing_both_distinct_graphs_keeps_every_wire_and_every_rejection512]

theorem dual_materialized_historical_source_rejects_the_original_structural_cycle512 :
    (withOriginalRootCycle512.bind computeDualMaterializedC415Packet512).isSome = false :=
  by decide +kernel

end LegacyFixture511
end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
