import Yulang.GeneralDeclarativeI65I74G21AlignedAlternatesUnderErasure538

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Kind Registry Parameter)
open CommonRoleGraphBisimulation (ObservationallyEqual)
open Yulang.QuotientObservation471 (Wire ExactPartition classOf graphOf projectNode ReturnsUpToEquality
  exact_classes_are_regular_observation_equality)

def JointTypedNominalRewrites538 (table : GraphTable537 n) (after : SortedGraph537 n) : Prop :=
  ∀ i, after i = (table i).label ∨
    ∃ key previous written targets,
      (table i).label = .nominal key previous ∧
      after i = .nominal key (pairedAlternateTypedEdges538 previous targets) ∧
      OrderedFiniteAlignment537 table previous written targets

theorem complete_alternate_alignment_does_not_reorder_or_drop_any_kind538
    {table : GraphTable537 n} {before written targets}
    (align : OrderedFiniteAlignment537 table before written targets) :
    (pairedAlternateTypedEdges538 before targets).map Prod.fst = before.map Prod.fst := by
  induction align with
  | nil => rfl
  | cons _ _ _ ih => exact congrArg (List.cons _) ih

theorem complete_alternate_alignment_reads_exact_ordered_targets538
    {table : GraphTable537 n} {before written targets}
    (align : OrderedFiniteAlignment537 table before written targets) :
    (pairedAlternateTypedEdges538 before targets).map Prod.snd = targets := by
  induction align with
  | nil => rfl
  | cons _ _ _ ih => exact congrArg (List.cons _) ih

theorem joint_rewrites_preserve_kinds_ground_and_closed_registry538
    {table : GraphTable537 n} {after : SortedGraph537 n} {reg : Registry}
    (raw : JointTypedNominalRewrites538 table after)
    (closed : ExactSortedClosure537 fun i => (table i).label)
    (registry : ScopedDeclaredRegistry538 (fun i => (table i).label) reg) :
    (∀ i, (after i).kind = (table i).label.kind) ∧
    ExactSortedClosure537 after ∧ ScopedDeclaredRegistry538 after reg := by
  have kind (i : Fin n) : (after i).kind = (table i).label.kind := by
    rcases raw i with same|⟨_,_,_,_,prev,next,_⟩
    · rw [same]
    · rw [prev,next]
      rfl
  refine ⟨kind,?_ ,?_⟩
  · intro i
    rcases raw i with same|⟨_,_,_,_,prev,next,align⟩
    · have h := closed i
      change completeSortedNode537 (fun x => (table x).label) (table i).label at h
      rw [same]
      cases state : (table i).label with
      | unresolved k => rw [state] at h; exact h
      | ground c => trivial
      | nominal tag children =>
        rw [state] at h
        intro e pos
        exact (kind e.2).trans (h e pos)
    · rw [next]
      intro e member
      exact (kind e.2).trans (all_certified_ordered_alternate_targets_are_well_kinded538 align e member)
  · intro i key edges node
    rcases raw i with same|⟨k,es,_,_,prev,next,align⟩
    · rw [same] at node
      exact registry i key edges node
    · rw [next] at node
      obtain ⟨rfl,rfl⟩ := SortedNode537.nominal.inj node
      obtain ⟨decl,installed,ordered⟩ := registry i k es prev
      exact ⟨decl,installed,(complete_alternate_alignment_does_not_reorder_or_drop_any_kind538 align).trans ordered⟩

theorem both_minimal_partitions_survive_every_coordinated_exact_typed_rewrite538
    {table : GraphTable537 n} {after : SortedGraph537 n} {reg : Registry}
    (raw : JointTypedNominalRewrites538 table after)
    (closed : ExactSortedClosure537 fun i => (table i).label)
    (registry : ScopedDeclaredRegistry538 (fun i => (table i).label) reg)
    {a b : Nat} {full : Wire n a} {decl : Wire n b}
    (allFull : ExactPartition table.graph full)
    (allDecl : ExactPartition (erasedDeclaredGraph538 (fun i => (table i).label) reg) decl) :
    ExactPartition (sortedToGraph537 after) full ∧ ExactPartition (erasedDeclaredGraph538 after reg) decl := by
  have afterValid := joint_rewrites_preserve_kinds_ground_and_closed_registry538 raw closed registry
  have noUnknown := verified_sorted_graph_cannot_default_a_vertex_to_unresolved537
    ((typed_graph_closure_is_exactly_total_and_kind_correct537 _).mpr afterValid.2.1)
  have noUnresolved := declared_erased_graph_has_no_unresolved_vertices_when_both_checks_hold538
      afterValid.2.1 afterValid.2.2
  constructor
  · apply coordinated_replacements_with_the_same_projected_nodes_share_one_exact_partition538 allFull noUnknown
    intro i
    rcases raw i with equal|⟨key,prior,written,targets,before,next,ordered⟩
    · simp [GraphTable537.graph,sortedToGraph537,equal]
    · have transfer := ordered_alignment_preserves_every_quotient_successor537 ordered allFull
      have target := complete_alternate_alignment_reads_exact_ordered_targets538 ordered
      simp [GraphTable537.graph,sortedToGraph537,before,next,SortedNode537.node,projectNode,target,transfer]
  · apply coordinated_replacements_with_the_same_projected_nodes_share_one_exact_partition538 allDecl noUnresolved
    intro i
    rcases raw i with equal|⟨key,prior,written,targets,before,next,ordered⟩
    · simp [erasedDeclaredGraph538,equal]
    · obtain ⟨p,found,_⟩ := registry i key prior before
      have relate := finite_alternative_pairs_each_original_kind_with_an_equal_observation_target538 ordered
      have transfer (u v : Fin n) (r : ObservationallyEqual table.graph u v) : classOf decl u = classOf decl v :=
        (exact_classes_are_regular_observation_equality allDecl u v).mpr (fun d =>
          sorted_relations_survive_authoritative_declared_erasures538 registry
             (fun _ _ hh => every_exact_typed_graph_observation_pair_is_a_sorted_step538 closed hh) d u v r)
      have keep := deleting_same_declared_slots_preserves_ordered_related_children538 (f:=classOf decl) transfer p relate
      simp [erasedDeclaredGraph538,before,next,found,projectNode,keep]

theorem both_scoped_return_predicates_are_stable_under_every_coordinated_typed_rewrite538
    {table : GraphTable537 n} {after : SortedGraph537 n} {reg : Registry}
    (raw : JointTypedNominalRewrites538 table after)
    (closed : ExactSortedClosure537 fun i => (table i).label)
    (registry : ScopedDeclaredRegistry538 (fun i => (table i).label) reg) (i : Fin n) :
    (ReturnsUpToEquality (sortedToGraph537 after) i ↔ ReturnsUpToEquality table.graph i) ∧
    (ReturnsUpToEquality (erasedDeclaredGraph538 after reg) i ↔
      ReturnsUpToEquality (erasedDeclaredGraph538 (fun x => (table x).label) reg) i) := by
  have fullClosed := verified_sorted_graph_cannot_default_a_vertex_to_unresolved537
    ((typed_graph_closure_is_exactly_total_and_kind_correct537 _).mpr closed)
  have declClosed := declared_erased_graph_has_no_unresolved_vertices_when_both_checks_hold538 closed registry
  have oldFull := Yulang.QuotientObservation471.every_complete_graph_has_a_finite_partition fullClosed
  have oldDecl := Yulang.QuotientObservation471.every_complete_graph_has_a_finite_partition declClosed
  have exact := both_minimal_partitions_survive_every_coordinated_exact_typed_rewrite538 raw closed registry oldFull oldDecl
  refine ⟨?_,?_⟩
  · exact (Yulang.QuotientObservation471.quotient_cycle_iff_returns_up_to_equality exact.1 i).symm.trans
      (Yulang.QuotientObservation471.quotient_cycle_iff_returns_up_to_equality oldFull i)
  · exact (Yulang.QuotientObservation471.quotient_cycle_iff_returns_up_to_equality exact.2 i).symm.trans
      (Yulang.QuotientObservation471.quotient_cycle_iff_returns_up_to_equality oldDecl i)

end Yulang.G21OriginalKind535
