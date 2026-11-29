import Yulang.GeneralDeclarativeI65I74G07PrecontractLiteralOpposites513

set_option maxHeartbeats 26000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open Checker408 (Problem)
open ClosedResidual415 (VerifiedClosed)
open OpenTail414 (allRawRows496 boundNames496 initialBounds496 boundGenerators496
  bound_graph_is_contained496 visibleVariablePairs496)
open OpenTail414.FiniteClosure496 (Graph lookup run)

def precontractedRawStrictBounds513 (s : Raw511) : DirectedClassTable513 :=
  precontractLiteralDirectedTable513 (boundNames496 s) (boundGenerators496 s)

theorem precontracted_raw_strict_directed_read_is_the_old_bound_read513 (s : Raw511) :
    (precontractedRawStrictBounds513 s).read =
      lookup (materializeClosedPairs512 (boundNames496 s) (initialBounds496 s)) := by
  rw [materializing_then_reading_expected_pair_data_is_exactly_the_old_closure512]
  exact precontracting_only_written_opposites_then_closing_exactly_preserves_every_directed_bit513
    _ _ (bound_graph_is_contained496 s)

def rawAliasSeedsFromPrecontractedBounds513 (s : Raw511) : Graph :=
  let table := precontractedRawStrictBounds513 s
  let vars := visibleVariablePairs496 (allRawRows496 s)
  fun a b => (table.read a b && table.read b a) ||
    (vars.contains (a,b) || vars.contains (b,a))

theorem precontracted_strict_bound_checks_preserve_the_original_raw_alias_generators513 (s : Raw511) :
    rawAliasSeedsFromPrecontractedBounds513 s = rawAliasSeedsFromStrictBounds513 s := by
  simp only [rawAliasSeedsFromPrecontractedBounds513,rawAliasSeedsFromStrictBounds513,
    precontracted_raw_strict_directed_read_is_the_old_bound_read513]

def precontractedRawAliasTable513 (s : Raw511) : RawAliasRepresentativeTable513 :=
  let pool := rawAliasActualNames513 s
  scanAliasGeneratorGrid513 pool pool (rawAliasSeedsFromPrecontractedBounds513 s)
    (identityRawAliasTable513 pool)

theorem precontracting_raw_directed_bounds_preserves_the_entire_alias_table513 (s : Raw511) :
    precontractedRawAliasTable513 s = incrementalOriginalRawAliasTable513 s := by
  simp only [precontractedRawAliasTable513,incrementalOriginalRawAliasTable513,
    precontracted_strict_bound_checks_preserve_the_original_raw_alias_generators513]

def precontractedMixedStrictBounds513 (s : Raw511) : DirectedClassTable513 :=
  precontractLiteralDirectedTable513 (mixedBoundPool512 s) (mixedBoundEdges512 s)

theorem precontracting_historical_mixed_directed_bounds_preserves_the_old_strict_relation513 (s : Raw511) :
    (precontractedMixedStrictBounds513 s).read = mixedDirectedGraph512 s :=
  precontracting_only_written_opposites_then_closing_exactly_preserves_every_directed_bit513
    _ _ (every_original_mixed_bound_edge_stays_within_its_computed_pool512 s)

def precontractedHistoricalRankTables513 (s : Raw511) (anchor : Nat) : SharedOriginalRankTables512 :=
  let repr := precontractedMixedStrictBounds513 s
  let d := fun a b => repr.read a b
  let pool := originalMixedStructuralPool512 s anchor
  let traceRows := materializeClosedPairs512 pool (cachedMixedStructuralOn512 s d)
  ⟨d,pool,lookup traceRows⟩

theorem both_precontracted_rank_reads_are_the_original_historical_tables513 (s : Raw511) (anchor : Nat) :
    precontractedHistoricalRankTables513 s anchor = (buildMaterializedOriginalTables512 s anchor).read := by
  rw [reading_materialized_original_tables_is_exactly_reading_the_shared_graph512]
  simp only [precontractedHistoricalRankTables513,sharedOriginalRankTables512,
    materializing_then_reading_expected_pair_data_is_exactly_the_old_closure512,
    precontracting_historical_mixed_directed_bounds_preserves_the_old_strict_relation513]

def discoverC415WithPrecontractedRawBounds513 (p : Problem) : Option (VerifiedClosed p) :=
  let s := p.state.core.current.ordinary
  let t := precontractedRawAliasTable513 s
  discoverC415ThroughExactOldRawCallback513 p (originalSiteWithRepresentativeTable513 s t)
    (fun n => the_original_raw_site_callback_only_depends_on_the_exact_old_alias_relation513 s
      (rawAliasRepresentativeBit513 t)
      (by
        change rawAliasRepresentativeBit513 (precontractedRawAliasTable513 s) = _
        rw [precontracting_raw_directed_bounds_preserves_the_entire_alias_table513]
        exact incremental_pair_free_raw_alias_closure_reads_the_exact_original_rule513 s) n)

theorem the_precontracted_raw_reader_preserves_every_dependent_C415_selection513 (p : Problem) :
    discoverC415WithPrecontractedRawBounds513 p = discoverOldClosedSelection511 p :=
  any_exact_raw_callback_returns_the_entire_same_dependent_C415_discovery513 p _ _

def computePrecontractedC415Packet513 (p : Problem) : Option CompactSparseC415Packet511 := do
  let v ← discoverC415WithPrecontractedRawBounds513 p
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

theorem precontracting_both_distinct_directed_graphs_preserves_every_complete_C415_option513 (p : Problem) :
    computePrecontractedC415Packet513 p = computeDualMaterializedC415Packet512 p := by
  rw [← incremental_alias_classes_preserve_every_C415_wire_and_rejection513]
  simp only [computePrecontractedC415Packet513,computeIncrementalC415Packet513,
    the_precontracted_raw_reader_preserves_every_dependent_C415_selection513,
    incremental_alias_classes_preserve_entire_dependent_C415_discovery513,
    both_precontracted_rank_reads_are_the_original_historical_tables513]


theorem precontracted_raw_and_historical_rank_do_not_identify_the_regular_gap513 :
    originalSiteWithRepresentativeTable513 actualRegularRecordGap512
      (precontractedRawAliasTable513 actualRegularRecordGap512) 0 = false ∧
      sharedNonemptyReachOn512
        (precontractedHistoricalRankTables513 actualRegularRecordGap512 0) 0 0 = true := by decide +kernel

namespace LegacyFixture511

def precontractedOnConnected513 (n : Nat) : Option (List (Nat × Nat)) :=
  (connectedAuthoredC415513 n).bind fun p =>
    (computePrecontractedC415Packet513 p).map sparseC415Widths512

theorem precontracted_reader_matches_every_connected_authored_complete_width513 (n : Nat) :
    precontractedOnConnected513 n = dualOnConnected513 n := by
  simp only [precontractedOnConnected513,dualOnConnected513,
    precontracting_both_distinct_directed_graphs_preserves_every_complete_C415_option513]

theorem eight_connected_authored_edges_precontract_only_the_nonempty_historical_directed_graph513 :
    let s := connectedPaddedOrdinary513 8
    let a := precontractedRawStrictBounds513 s
    let b := precontractedMixedStrictBounds513 (trimmableGraphRelationships512 s)
    a.nameToClass.addresses.length = 0 ∧ a.classReach.length = 0 ∧
      b.nameToClass.addresses.length = 9 ∧ b.classNames.length = 1 ∧ b.classReach.length = 1 := by decide +kernel

def authoredRawDirectedIntervalControl513 : Raw511 :=
  let s := connectedPaddedOrdinary513 0
  { s with normal := {s.normal with intervals := [(1024,1025),(1025,1024),(1025,1026)]} }

theorem precontracted_raw_strict_bounds_keep_real_written_asymmetric_paths513 :
    let t := precontractedRawStrictBounds513 authoredRawDirectedIntervalControl513
    t.nameToClass.addresses.length = 3 ∧ t.classNames.length = 2 ∧ t.classReach.length = 2 ∧
      t.read 1024 1026 = true ∧ t.read 1026 1024 = false ∧ t.read 1026 1026 = false := by decide +kernel

end LegacyFixture511
end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
