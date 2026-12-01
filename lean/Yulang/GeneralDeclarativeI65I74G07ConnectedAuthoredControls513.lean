import Yulang.GeneralDeclarativeI65I74G07ConnectedC415Rows513
import Yulang.GeneralDeclarativeI65I74G07ExactSparsePacketStorage513

set_option maxHeartbeats 24000000

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.LegacyFixture511

open Checker408 (Problem)

def connectedAuthoredC415513 (n : Nat) : Option Problem :=
  build [parent,child] (connectedPaddedOrdinary513 n)

def rankOnlyOnConnected513 (n : Nat) : Option (List (Nat × Nat)) :=
  (connectedAuthoredC415513 n).bind fun p =>
    (computeMaterializedOriginalC415Packet512 p).map sparseC415Widths512

def dualOnConnected513 (n : Nat) : Option (List (Nat × Nat)) :=
  (connectedAuthoredC415513 n).bind fun p =>
    (computeDualMaterializedC415Packet512 p).map sparseC415Widths512

theorem both_connected_benchmark_functions_return_identical_widths_for_every_chain513 (n : Nat) :
    rankOnlyOnConnected513 n = dualOnConnected513 n := by
  simp only [rankOnlyOnConnected513,dualOnConnected513,
    materializing_both_distinct_graphs_keeps_every_wire_and_every_rejection512,
    materialized_original_producer_equals_the_entire_previous_sparse_wire512]

theorem actual_connected_typed_aliases_preserve_the_exact_historical_where_occurrence513 :
    ((connectedAuthoredC415513 8).bind fun p =>
      ((computeDualMaterializedC415Packet512 p).bind (replaySparseC415Direct511 p)).map fun v =>
        (v.rows.residual,v.parent.event.kids.map GeneralDeclarativeI65.Request.occurrence,
          v.parent.candidate.ordinal,v.child.candidate.ordinal)) = some (3,[[61,0]],0,1) :=
  by decide +kernel

def authoredTwoWhereC415Control513 : Option Problem :=
  build [{parent with requirements := parent.requirements ++ [OpenTail414.tailRequirement 8 8 67]},child]
    (connectedPaddedOrdinary513 2)

theorem two_real_where_clauses_build_but_are_outside_this_two_field_historical_reader513 :
    (authoredTwoWhereC415Control513.map fun p => (computeDualMaterializedC415Packet512 p).isSome) =
      some false :=
  by decide +kernel

structure CountedConnectedTables513 where
  originalRawAliasPairs : Nat
  historicalBoundPairs : Nat
  historicalShapePairs : Nat
  allPacketEntries : Nat
  allPaletteSlots : Nat
  deriving Repr, DecidableEq

def countedConnectedTables513 (n : Nat) : Option CountedConnectedTables513 := do
  let p ← connectedAuthoredC415513 n
  let w ← computeDualMaterializedC415Packet512 p
  let picked ← discoverClosedWithMaterializedRawPairs512 p
  let raw := p.state.core.current.ordinary
  let mixed := buildMaterializedOriginalTables512 (trimmableGraphRelationships512 raw) picked.rows.root
  let widths := sparseC415Widths512 w
  pure ⟨(materializedOriginalRawAliasPairs512 raw).length,mixed.boundPairs.length,mixed.tracePairs.length,
    (widths.map Prod.fst).sum,(widths.map Prod.snd).sum⟩

theorem connected_controls_count_graph_relation_cells_separately_from_packet_entries513 :
    (countedConnectedTables513 4).map CountedConnectedTables513.allPacketEntries = some 36 :=
  by decide +kernel

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.LegacyFixture511
