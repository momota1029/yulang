import Yulang.GeneralDeclarativeI65I74G07DirectedClassStorage513
import Yulang.GeneralDeclarativeI65I74G07PairMaterializationBound513

set_option maxHeartbeats 22000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open Checker408 (Problem)
open OpenTail414.FiniteClosure496 (Graph Contained run lookup)

def historicalDirectedClassTable513 (s : Raw511) : DirectedClassTable513 :=
  packClosedDirectedRelation513 (mixedBoundPool512 s) (mixedDirectedGraph512 s)

theorem the_condensed_directed_relation_has_at_most_the_class_square513 (pool : List Nat) (g : Graph) :
    (packClosedDirectedRelation513 pool g).classReach.length ≤
      (packClosedDirectedRelation513 pool g).classNames.length *
        (packClosedDirectedRelation513 pool g).classNames.length :=
  tabulation_retains_at_most_one_cartesian_basis_of_pairs513 _ _

theorem the_historical_directed_class_table_retains_the_entire_strict_bound_graph513 (s : Raw511) :
    (historicalDirectedClassTable513 s).read = mixedDirectedGraph512 s := by
  apply pack_closed_directed_relation_preserves_all_nonempty_directed_bits513
  · exact finite_nonempty_directed_closure_retains_both_actual_endpoints513 _ _
      (every_original_mixed_bound_edge_stays_within_its_computed_pool512 s)
  · exact finite_nonempty_directed_closure_is_transitive513 _ _
      (every_original_mixed_bound_edge_stays_within_its_computed_pool512 s)

def exactClosedDirectedTables513 (s : Raw511) (anchor : Nat) : SharedOriginalRankTables512 :=
  let directed := (historicalDirectedClassTable513 s).read
  let pool := originalMixedStructuralPool512 s anchor
  ⟨directed,pool,run pool (cachedMixedStructuralOn512 s directed)⟩

theorem directed_storage_only_does_not_change_the_complete_historical_rank_tables513
    (s : Raw511) (anchor : Nat) :
    exactClosedDirectedTables513 s anchor = (buildMaterializedOriginalTables512 s anchor).read := by
  rw [reading_materialized_original_tables_is_exactly_reading_the_shared_graph512]
  simp only [exactClosedDirectedTables513,sharedOriginalRankTables512,
    the_historical_directed_class_table_retains_the_entire_strict_bound_graph513]

def computeDirectedClassC415Packet513 (p : Problem) : Option CompactSparseC415Packet511 := do
  let v ← discoverC415WithIncrementalRawAlias513 p
  let rows ← computeHistoricalC415RowAddresses511 p v.rows
  let s := p.state.core.current.ordinary
  let table := exactClosedDirectedTables513 (trimmableGraphRelationships512 s) v.rows.root
  let root ← deriveUsingOriginalTables512 s table v.rows.root
  let integer ← deriveUsingOriginalTables512 s table v.rows.intSlot
  let residual ← deriveUsingOriginalTables512 s table v.rows.residual
  let string ← deriveUsingOriginalTables512 s table v.rows.strSlot
  let w : CompactSparseC415Packet511 :=
    ⟨rows,v.parent.candidate.ordinal,v.child.candidate.ordinal,root,integer,residual,string⟩
  if (replaySparseC415Direct511 p w).isSome then some w else none

theorem changing_both_graph_representations_preserves_the_entire_C415_packet513 (p : Problem) :
    computeDirectedClassC415Packet513 p = computeDualMaterializedC415Packet512 p := by
  rw [← incremental_alias_classes_preserve_every_C415_wire_and_rejection513]
  simp only [computeDirectedClassC415Packet513,computeIncrementalC415Packet513,
    directed_storage_only_does_not_change_the_complete_historical_rank_tables513]

def directedAsymmetryFixture513 : DirectedClassTable513 :=
  let seed := lookup [(0,1),(1,0),(1,2)]
  packClosedDirectedRelation513 [0,1,2,3] (run [0,1,2,3] seed)

theorem a_condensed_directed_read_preserves_direction_and_strict_diagonals513 :
    directedAsymmetryFixture513.classNames.length = 3 ∧
      directedAsymmetryFixture513.classReach.length = 2 ∧
      directedAsymmetryFixture513.read 0 2 = true ∧
      directedAsymmetryFixture513.read 2 0 = false ∧
      directedAsymmetryFixture513.read 0 0 = true ∧
      directedAsymmetryFixture513.read 2 2 = false ∧
      directedAsymmetryFixture513.read 1000003 1000003 = false := by decide +kernel

namespace LegacyFixture511

theorem the_historical_connected_directed_table_has_81_pairs_or_one_class_pair513 :
    let src := trimmableGraphRelationships512 (connectedPaddedOrdinary513 8)
    let data := historicalDirectedClassTable513 src
    (materializeClosedPairs512 (mixedBoundPool512 src) (lookup (mixedBoundEdges512 src))).length = 81 ∧
      data.nameToClass.addresses.length = 9 ∧ data.classNames.length = 1 ∧
      data.classReach.length = 1 := by decide +kernel

end LegacyFixture511
end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
