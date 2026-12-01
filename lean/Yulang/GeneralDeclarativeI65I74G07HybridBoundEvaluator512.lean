import Yulang.GeneralDeclarativeI65I74G07HybridStructuralRank512
import Yulang.GeneralDeclarativeI65I74G07ExecutableBoundGrades511

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open OpenTail414 (boundGenerators496 boundNames496 initialBounds496 directedBoundGraph496
  bound_graph_is_contained496)
open OpenTail414.FiniteClosure496 (Graph lookup Contained run run_exact)

def mixedBoundEdges512 (s : Raw511) : List (Nat × Nat) :=
  boundGenerators496 s ++ s.equations.flatMap flatBounds511

def mixedBoundPool512 (s : Raw511) : List Nat :=
  ((mixedBoundEdges512 s).flatMap fun edge => [edge.1,edge.2]).eraseDups

def mixedDirectedGraph512 (s : Raw511) : Graph :=
  run (mixedBoundPool512 s) (lookup (mixedBoundEdges512 s))

def mixedDirectedBit512 (s : Raw511) (a b : Nat) : Bool :=
  (a == b) || mixedDirectedGraph512 s a b

theorem every_original_mixed_bound_edge_stays_within_its_computed_pool512 (s : Raw511) :
    Contained (lookup (mixedBoundEdges512 s)) (mixedBoundPool512 s) := by
  intro a b known
  have member := List.contains_iff_mem.mp known
  exact ⟨List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨(a,b),member,List.mem_cons_self⟩),
    List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨(a,b),member,List.mem_cons_of_mem _ List.mem_cons_self⟩)⟩

theorem the_original_mixed_initial_graph_reads_exactly_the_same_literal_edges512 (s : Raw511) :
    lookup (mixedBoundEdges512 s) = initialBounds496 (foldFlatRowsIntoBounds511 s) := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  simp only [lookup,initialBounds496,List.contains_iff_mem,mixedBoundEdges512,boundGenerators496,
    foldFlatRowsIntoBounds511,List.mem_append]
  constructor
  · rintro ((interval|atom)|flat)
    · exact Or.inl (Or.inl interval)
    · exact Or.inr atom
    · exact Or.inl (Or.inr flat)
  · rintro ((interval|flat)|atom)
    · exact Or.inl (Or.inl interval)
    · exact Or.inr flat
    · exact Or.inl (Or.inr atom)

theorem mixed_bound_bit_without_a_copied_snapshot_matches_the_old_folded_bit512
    (s : Raw511) (a b : Nat) :
    mixedDirectedBit512 s a b = executablePredBit511 (foldFlatRowsIntoBounds511 s) a b := by
  unfold mixedDirectedBit512 executablePredBit511
  congr 1
  apply Bool.eq_iff_iff.mpr
  unfold mixedDirectedGraph512 directedBoundGraph496
  rw [run_exact (every_original_mixed_bound_edge_stays_within_its_computed_pool512 s),
    run_exact (bound_graph_is_contained496 _),
    the_original_mixed_initial_graph_reads_exactly_the_same_literal_edges512]

theorem mixed_directed_bit_decides_the_independent_original_source_relation512
    (s : Raw511) (a b : Nat) :
    mixedDirectedBit512 s a b = true ↔ HybridBoundReach512 s a b := by
  rw [mixed_bound_bit_without_a_copied_snapshot_matches_the_old_folded_bit512]
  exact (executable_predecessor_bit_is_the_existing_directed_bound511 ..).trans
    (folded_bound_is_exactly_an_original_mixed_directed_path512 s a b)

def mixedAliasBit512 (s : Raw511) (a b : Nat) :=
  mixedDirectedBit512 s a b && mixedDirectedBit512 s b a

theorem mixed_alias_bit_is_exact_and_implies_model_equivalence512 (s : Raw511) (a b : Nat) :
    mixedAliasBit512 s a b = true ↔ HybridSourceAlias512 s a b := by
  simp [mixedAliasBit512,HybridSourceAlias512,Bool.and_eq_true,
    mixed_directed_bit_decides_the_independent_original_source_relation512]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
