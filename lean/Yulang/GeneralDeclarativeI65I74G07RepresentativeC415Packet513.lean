import Yulang.GeneralDeclarativeI65I74G07C415ExactRawCallbackDiscovery513

set_option maxHeartbeats 26000000

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open OpenTail414 (checkRawSiteCycle496)

def computeRepresentativeC415Packet513 (p : Problem) : Option CompactSparseC415Packet511 := do
  let v ← discoverC415WithRawRepresentativeTable513 p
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

theorem original_raw_alias_compression_preserves_every_emitted_packet_and_rejection513
    (p : Problem) :
    computeRepresentativeC415Packet513 p = computeDualMaterializedC415Packet512 p := by
  simp only [computeRepresentativeC415Packet513,computeDualMaterializedC415Packet512,
    original_raw_representative_storage_cannot_change_a_single_C415_discovery513,
    exact_materialized_raw_discovery_returns_the_same_dependent_original_source512]

theorem representative_original_raw_read_does_not_promote_the_mixed_rank_rule513 :
    originalSiteWithRepresentativeTable513 actualRegularRecordGap512
      (materializedRawAliasRepresentativeTable513 actualRegularRecordGap512) 0 = false ∧
      cachedOriginalRankCycle512 actualRegularRecordGap512 0 = true := by decide +kernel

namespace LegacyFixture511

def representativeOnConnected513 (n : Nat) : Option (List (Nat × Nat)) :=
  (connectedAuthoredC415513 n).bind fun p =>
    (computeRepresentativeC415Packet513 p).map sparseC415Widths512

theorem representative_reader_keeps_the_same_widths_for_every_connected_typed_chain513 (n : Nat) :
    representativeOnConnected513 n = dualOnConnected513 n := by
  simp only [representativeOnConnected513,dualOnConnected513,
    original_raw_alias_compression_preserves_every_emitted_packet_and_rejection513]

theorem an_eight_edge_actual_component_uses_ten_rows_instead_of_eighty_two_pairs513 :
    (materializedRawAliasRepresentativeTable513 (connectedPaddedOrdinary513 8)).addresses.length = 10 ∧
    (materializedOriginalRawAliasPairs512 (connectedPaddedOrdinary513 8)).length = 82 := by decide +kernel

end LegacyFixture511
end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
