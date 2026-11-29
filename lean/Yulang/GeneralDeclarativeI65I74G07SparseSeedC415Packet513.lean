import Yulang.GeneralDeclarativeI65I74G07SparseRawAliasSeeds513

set_option maxHeartbeats 26000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open ClosedResidual415 (VerifiedClosed)

def discoverC415WithSparseRawSeeds513 (p : Problem) : Option (VerifiedClosed p) :=
  let s := p.state.core.current.ordinary
  let t := sparseOriginalRawAliasTable513 s
  discoverC415ThroughExactOldRawCallback513 p (originalSiteWithRepresentativeTable513 s t)
    (fun n => the_original_raw_site_callback_only_depends_on_the_exact_old_alias_relation513 s
      (rawAliasRepresentativeBit513 t)
      (merging_only_one_raw_witness_per_bound_name_and_literal_variables_is_exact513 s) n)

theorem sparse_raw_seed_discovery_keeps_the_same_entire_dependent_original_occurrence513 (p : Problem) :
    discoverC415WithSparseRawSeeds513 p = discoverOldClosedSelection511 p :=
  any_exact_raw_callback_returns_the_entire_same_dependent_C415_discovery513 p _ _

def computeSparseRawSeedC415Packet513 (p : Problem) : Option CompactSparseC415Packet511 := do
  let v ← discoverC415WithSparseRawSeeds513 p
  let rows ← computeHistoricalC415RowAddresses511 p v.rows
  let s := p.state.core.current.ordinary
  let table := precontractedHistoricalRankTables513 (trimmableGraphRelationships512 s) v.rows.root
  let root ← deriveUsingOriginalTables512 s table v.rows.root
  let integer ← deriveUsingOriginalTables512 s table v.rows.intSlot
  let residual ← deriveUsingOriginalTables512 s table v.rows.residual
  let string ← deriveUsingOriginalTables512 s table v.rows.strSlot
  let w : CompactSparseC415Packet511 :=
    ⟨rows,v.parent.candidate.ordinal,v.child.candidate.ordinal,root,integer,residual,string⟩
  if (replaySparseC415Direct511 p w).isSome then some w else none

theorem sparse_raw_seed_and_quotient_bound_packet_is_the_entire_historical_C415_option513 (p : Problem) :
    computeSparseRawSeedC415Packet513 p = computeDualMaterializedC415Packet512 p := by
  rw [← precontracting_both_distinct_directed_graphs_preserves_every_complete_C415_option513]
  simp only [computeSparseRawSeedC415Packet513,computePrecontractedC415Packet513,
    sparse_raw_seed_discovery_keeps_the_same_entire_dependent_original_occurrence513,
    the_precontracted_raw_reader_preserves_every_dependent_C415_selection513]

theorem sparse_raw_seed_original_gap_is_still_raw_false_and_historical_true513 :
    originalSiteWithRepresentativeTable513 actualRegularRecordGap512
      (sparseOriginalRawAliasTable513 actualRegularRecordGap512) 0 = false ∧
      sharedNonemptyReachOn512
        (precontractedHistoricalRankTables513 actualRegularRecordGap512 0) 0 0 = true := by decide +kernel

namespace LegacyFixture511

def sparseSeedOnConnected513 (n : Nat) : Option (List (Nat × Nat)) :=
  (connectedAuthoredC415513 n).bind fun p =>
    (computeSparseRawSeedC415Packet513 p).map sparseC415Widths512

theorem the_sparse_seed_reader_matches_the_connected_typed_chain_for_every_length513 (n : Nat) :
    sparseSeedOnConnected513 n = dualOnConnected513 n := by
  simp only [sparseSeedOnConnected513,dualOnConnected513,
    sparse_raw_seed_and_quotient_bound_packet_is_the_entire_historical_C415_option513]

theorem nine_literal_raw_variable_seeds_suffice_on_the_eight_edge_chain513 :
    let s := connectedPaddedOrdinary513 8
    (sparseOriginalRawAliasEdges513 s).length = 9 ∧
      (sparseOriginalRawAliasTable513 s).addresses.length = 10 ∧
      (materializedOriginalRawAliasPairs512 s).length = 82 := by decide +kernel

end LegacyFixture511
end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
