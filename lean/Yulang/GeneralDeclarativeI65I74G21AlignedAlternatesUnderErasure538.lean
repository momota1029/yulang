import Yulang.GeneralDeclarativeI65I74G21OppositeErasureSign538

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Kind Registry)
open CommonRoleGraphBisimulation (observe ObservationallyEqual)
open CommonRoleRegularGraph (Graph)
open Yulang.QuotientObservation471 (Wire ExactPartition classOf graphOf projectNode checkPartition
  partition_check_exact exact_classes_are_regular_observation_equality ReturnsUpToEquality)

def pairedAlternateTypedEdges538 (as : List (Kind × Fin n)) (bs : List (Fin n)) :
    List (Kind × Fin n) :=
  List.zipWith (fun a b => (a.1,b)) as bs

theorem finite_alternative_pairs_each_original_kind_with_an_equal_observation_target538
    {table : GraphTable537 n} {left raw right}
    (ordered : OrderedFiniteAlignment537 table left raw right) :
    SortedEdgeStep538 (ObservationallyEqual table.graph) left (pairedAlternateTypedEdges538 left right) := by
  induction ordered with
  | nil => trivial
  | cons _ same _ ih => exact ⟨rfl,same,ih⟩

theorem all_certified_ordered_alternate_targets_are_well_kinded538
    {table : GraphTable537 n} {left raw right}
    (ordered : OrderedFiniteAlignment537 table left raw right) :
    ∀ a ∈ pairedAlternateTypedEdges538 left right, (table a.2).label.kind = a.1 := by
  induction ordered with
  | nil => intro _ imposs; cases imposs
  | @cons k child b a as raw bs original _ _ ih =>
    intro e member
    simp only [pairedAlternateTypedEdges538,List.zipWith_cons_cons,List.mem_cons] at member
    rcases member with rfl|tail
    · rcases original with ⟨_,_,_,kind⟩|⟨_,_,rfl,ground⟩
      · exact kind
      · change (table b).label.kind = .value
        rw [ground]
        rfl
    · exact ih e tail

theorem coordinated_replacements_with_the_same_projected_nodes_share_one_exact_partition538
    {g h : Graph n} {wire : Wire n k} (before : ExactPartition g wire)
    (closed : ∀ x, h x ≠ .unresolved)
    (preserve : ∀ i, projectNode (classOf wire) (g i) = projectNode (classOf wire) (h i)) :
    ExactPartition h wire := by
  refine ⟨closed,before.2.1,?_,before.2.2.2⟩
  intro i
  exact (before.2.2.1 i).trans (preserve i)

theorem an_aligned_alternate_keeps_the_same_minimal_partition_after_declared_erasure538
    {table : GraphTable537 n} {reg : Registry} {root : Fin n} {key left body targets}
    (closed : ExactSortedClosure537 fun i => (table i).label)
    (registry : ScopedDeclaredRegistry538 (fun i => (table i).label) reg)
    (node : (table root).label = .nominal key left)
    (same : OrderedFiniteAlignment537 table left body targets)
    {wire : Wire n k} (cert : ExactPartition (erasedDeclaredGraph538 (fun i => (table i).label) reg) wire) :
    ∃ decl, reg[key]? = some decl ∧
      ExactPartition
        (replaceNominalSuccessors537 (erasedDeclaredGraph538 (fun i => (table i).label) reg)
          root key (keptDeclaredChildren538 decl (pairedAlternateTypedEdges538 left targets))) wire := by
  obtain ⟨decl,found,_⟩ := registry root key left node
  refine ⟨decl,found,?_⟩
  let g := erasedDeclaredGraph538 (fun i => (table i).label) reg
  have children := finite_alternative_pairs_each_original_kind_with_an_equal_observation_target538 same
  have transfer (a b : Fin n) (eq : ObservationallyEqual table.graph a b) : classOf wire a = classOf wire b :=
    (exact_classes_are_regular_observation_equality cert a b).mpr (fun d =>
      sorted_relations_survive_authoritative_declared_erasures538 registry
        (fun _ _ ok => every_exact_typed_graph_observation_pair_is_a_sorted_step538 closed ok) d a b eq)
  have kept :=
    deleting_same_declared_slots_preserves_ordered_related_children538 (f:=classOf wire) transfer decl children
  apply coordinated_replacements_with_the_same_projected_nodes_share_one_exact_partition538 cert
  · intro i
    by_cases h : i = root
    · simp [replaceNominalSuccessors537,h]
    · simpa [replaceNominalSuccessors537,h] using cert.1 i
  · intro i
    by_cases h : i = root
    · subst i
      have actual : g root = .nominal key (keptDeclaredChildren538 decl left) := by
        simp [g,erasedDeclaredGraph538,node,found]
      change projectNode (classOf wire) (g root) =
        projectNode (classOf wire) (replaceNominalSuccessors537 g root key _ root)
      rw [actual]
      simp [replaceNominalSuccessors537,projectNode,kept]
    · simp [replaceNominalSuccessors537,h]

theorem one_aligned_raw_alternative_cannot_change_a_scoped_declared_return538
    {table : GraphTable537 n} {reg : Registry} {root : Fin n} {key left body targets}
    (closed : ExactSortedClosure537 fun i => (table i).label)
    (registry : ScopedDeclaredRegistry538 (fun i => (table i).label) reg)
    (node : (table root).label = .nominal key left)
    (same : OrderedFiniteAlignment537 table left body targets) (i : Fin n) :
    ∃ decl, reg[key]? = some decl ∧
      (ReturnsUpToEquality
        (replaceNominalSuccessors537 (erasedDeclaredGraph538 (fun i => (table i).label) reg)
          root key (keptDeclaredChildren538 decl (pairedAlternateTypedEdges538 left targets))) i ↔
        ReturnsUpToEquality (erasedDeclaredGraph538 (fun i => (table i).label) reg) i) := by
  have valid := declared_erased_graph_has_no_unresolved_vertices_when_both_checks_hold538 closed registry
  have before := Yulang.QuotientObservation471.every_complete_graph_has_a_finite_partition valid
  obtain ⟨decl,found,after⟩ :=
    an_aligned_alternate_keeps_the_same_minimal_partition_after_declared_erasure538 closed registry node same before
  exact ⟨decl,found,(Yulang.QuotientObservation471.quotient_cycle_iff_returns_up_to_equality after i).symm.trans
    (Yulang.QuotientObservation471.quotient_cycle_iff_returns_up_to_equality before i)⟩

end Yulang.G21OriginalKind535
