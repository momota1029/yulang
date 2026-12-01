import Yulang.GeneralDeclarativeI65I74G07RepresentativeC415Packet513
import Yulang.GeneralDeclarativeI65I74G07IncrementalOriginalRawAlias513

set_option maxHeartbeats 26000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open ClosedResidual415 (VerifiedClosed)

def discoverC415WithIncrementalRawAlias513 (p : Problem) : Option (VerifiedClosed p) :=
  let s := p.state.core.current.ordinary
  let t := incrementalOriginalRawAliasTable513 s
  discoverC415ThroughExactOldRawCallback513 p (originalSiteWithRepresentativeTable513 s t)
    (fun n => the_original_raw_site_callback_only_depends_on_the_exact_old_alias_relation513 s (rawAliasRepresentativeBit513 t)
      (incremental_pair_free_raw_alias_closure_reads_the_exact_original_rule513 s) n)

theorem incremental_alias_classes_preserve_entire_dependent_C415_discovery513 (p : Problem) :
    discoverC415WithIncrementalRawAlias513 p = discoverOldClosedSelection511 p :=
  any_exact_raw_callback_returns_the_entire_same_dependent_C415_discovery513 p _ _

def computeIncrementalC415Packet513 (p : Problem) : Option CompactSparseC415Packet511 := do
  let v ← discoverC415WithIncrementalRawAlias513 p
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

theorem incremental_alias_classes_preserve_every_C415_wire_and_rejection513 (p : Problem) :
    computeIncrementalC415Packet513 p = computeDualMaterializedC415Packet512 p := by
  simp only [computeIncrementalC415Packet513,computeDualMaterializedC415Packet512,
    incremental_alias_classes_preserve_entire_dependent_C415_discovery513,
    exact_materialized_raw_discovery_returns_the_same_dependent_original_source512]

theorem incremental_original_raw_read_retains_the_regular_mixed_inequality513 :
    originalSiteWithRepresentativeTable513 actualRegularRecordGap512
      (incrementalOriginalRawAliasTable513 actualRegularRecordGap512) 0 = false ∧
      cachedOriginalRankCycle512 actualRegularRecordGap512 0 = true := by decide +kernel

namespace LegacyFixture511

def incrementalOnConnected513 (n : Nat) : Option (List (Nat × Nat)) :=
  (connectedAuthoredC415513 n).bind fun p =>
    (computeIncrementalC415Packet513 p).map sparseC415Widths512

theorem incremental_reader_keeps_the_same_widths_for_every_connected_typed_chain513 (n : Nat) :
    incrementalOnConnected513 n = dualOnConnected513 n := by
  simp only [incrementalOnConnected513,dualOnConnected513,
    incremental_alias_classes_preserve_every_C415_wire_and_rejection513]

theorem the_incrementally_merged_eight_edge_fixture_has_ten_rows_not_eighty_two_pairs513 :
    (incrementalOriginalRawAliasTable513 (connectedPaddedOrdinary513 8)).addresses.length = 10 ∧
    (materializedOriginalRawAliasPairs512 (connectedPaddedOrdinary513 8)).length = 82 := by decide +kernel

end LegacyFixture511
end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
