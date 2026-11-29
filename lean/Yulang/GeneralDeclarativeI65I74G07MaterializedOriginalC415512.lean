import Yulang.GeneralDeclarativeI65I74G07MaterializedRankPairs512
import Yulang.GeneralDeclarativeI65I74G07SharedC415Fixture512

set_option maxHeartbeats 12000000

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)

def computeMaterializedOriginalC415Packet512 (p : Problem) : Option CompactSparseC415Packet511 := do
  let v ← discoverOldClosedSelection511 p
  let rows ← computeHistoricalC415RowAddresses511 p v.rows
  let s := p.state.core.current.ordinary
  let material := buildMaterializedOriginalTables512 s v.rows.root
  let table := material.read
  let root ← deriveUsingOriginalTables512 s table v.rows.root
  let integer ← deriveUsingOriginalTables512 s table v.rows.intSlot
  let residual ← deriveUsingOriginalTables512 s table v.rows.residual
  let string ← deriveUsingOriginalTables512 s table v.rows.strSlot
  let w : CompactSparseC415Packet511 :=
    ⟨rows,v.parent.candidate.ordinal,v.child.candidate.ordinal,root,integer,residual,string⟩
  if (replaySparseC415Direct511 p w).isSome then some w else none

theorem materialized_original_producer_is_exactly_the_shared_C415_producer512 (p : Problem) :
    computeMaterializedOriginalC415Packet512 p = computeSharedOriginalC415Packet512 p := by
  simp only [computeMaterializedOriginalC415Packet512,computeSharedOriginalC415Packet512,
    reading_materialized_original_tables_is_exactly_reading_the_shared_graph512]

theorem materialized_original_producer_equals_the_entire_previous_sparse_wire512 (p : Problem) :
    computeMaterializedOriginalC415Packet512 p = computeActualNameSparseC415Packet511 p :=
  (materialized_original_producer_is_exactly_the_shared_C415_producer512 p).trans
    (the_single_shared_original_graph_produces_the_exact_same_entire_C415_wire512 p)

namespace LegacyFixture511

def paddedMaterializedC415Widths512 (padding : Nat) : Option (List (Nat × Nat)) :=
  (paddedAuthoredC415512 padding).bind fun p =>
    (computeMaterializedOriginalC415Packet512 p).map sparseC415Widths512

theorem materialized_historical_replay_handles_the_actual_high_name_authored_fixture512 :
    paddedMaterializedC415Widths512 65536 = some [(5,6),(5,6),(5,6),(5,6)] := by decide +kernel

end LegacyFixture511
end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
