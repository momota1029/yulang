import Yulang.GeneralDeclarativeI65I74G21RecoveredAlternativeFixture537

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonRoleRegularGraph (Graph)
open Yulang.QuotientObservation471 (ExactPartition Wire classOf projectNode
  partition_check_exact exact_classes_are_regular_observation_equality replay)

theorem ordered_alignment_preserves_every_quotient_successor537
    {table : GraphTable537 n} {edges raw alternate}
    (align : OrderedFiniteAlignment537 table edges raw alternate)
    {w : Wire n k} (exact : ExactPartition table.graph w) :
    (edges.map Prod.snd).map (classOf w) = alternate.map (classOf w) := by
  induction align with
  | nil => rfl
  | cons _ same _ ih =>
    simp only [List.map_cons]
    rw [(exact_classes_are_regular_observation_equality exact ..).mpr same,ih]

def replaceNominalSuccessors537 (g : Graph n) (root : Fin n)
    (key : Nat) (successors : List (Fin n)) : Graph n :=
  fun x => if x = root then .nominal key successors else g x

theorem original_minimal_partition_also_certifies_an_aligned_replacement537
    {table : GraphTable537 n} {root key edges written alternate}
    (before : table.graph root = .nominal key (edges.map Prod.snd))
    (align : OrderedFiniteAlignment537 table edges written alternate)
    {w : Wire n k} (original : ExactPartition table.graph w) :
    ExactPartition (replaceNominalSuccessors537 table.graph root key alternate) w := by
  refine ⟨?_,original.2.1,?_,original.2.2.2⟩
  · intro x
    by_cases hit : x = root
    · simp [replaceNominalSuccessors537,hit]
    · simpa [replaceNominalSuccessors537,hit] using original.1 x
  · intro x
    by_cases hit : x = root
    · subst x
      rw [original.2.2.1 root, before]
      simp only [replaceNominalSuccessors537,ite_true,projectNode]
      rw [ordered_alignment_preserves_every_quotient_successor537 align original]
    · simpa [replaceNominalSuccessors537,hit] using original.2.2.1 x

theorem root_and_every_descendant_certificate_replay_is_invariant_for_aligned_alternates537
    {table : GraphTable537 n} {root key edges written alternate}
    (before : table.graph root = .nominal key (edges.map Prod.snd))
    (align : OrderedFiniteAlignment537 table edges written alternate)
    {w : Wire n k} (original : ExactPartition table.graph w) (i : Fin n) :
    replay (replaceNominalSuccessors537 table.graph root key alternate) i w =
      replay table.graph i w := by
  have after := original_minimal_partition_also_certifies_an_aligned_replacement537 before align original
  simp [replay, partition_check_exact.mpr original,partition_check_exact.mpr after]

theorem rewired_observations_agree_at_every_depth_and_vertex537
    {table : GraphTable537 n} {root key edges written alternate}
    (before : table.graph root = .nominal key (edges.map Prod.snd))
    (align : OrderedFiniteAlignment537 table edges written alternate)
    {w : Wire n k} (original : ExactPartition table.graph w) (d) (i : Fin n) :
    CommonRoleGraphBisimulation.observe (replaceNominalSuccessors537 table.graph root key alternate) d i =
      CommonRoleGraphBisimulation.observe table.graph d i := by
  have after := original_minimal_partition_also_certifies_an_aligned_replacement537 before align original
  exact (Yulang.QuotientObservation471.projection_preserves_each_observation after.2.2.1 d i).symm.trans
    (Yulang.QuotientObservation471.projection_preserves_each_observation original.2.2.1 d i)


theorem every_scoped_return_is_invariant_for_an_aligned_alternate537
    {table : GraphTable537 n} {root key edges written alternate}
    (before : table.graph root = .nominal key (edges.map Prod.snd))
    (align : OrderedFiniteAlignment537 table edges written alternate)
    (closed : ∀ j, table.graph j ≠ .unresolved) (i : Fin n) :
    Yulang.QuotientObservation471.ReturnsUpToEquality
        (replaceNominalSuccessors537 table.graph root key alternate) i ↔
      Yulang.QuotientObservation471.ReturnsUpToEquality table.graph i := by
  have old := Yulang.QuotientObservation471.every_complete_graph_has_a_finite_partition closed
  have new := original_minimal_partition_also_certifies_an_aligned_replacement537 before align old
  exact (Yulang.QuotientObservation471.quotient_cycle_iff_returns_up_to_equality new i).symm.trans
    (Yulang.QuotientObservation471.quotient_cycle_iff_returns_up_to_equality old i)

namespace Actual.Cyclic537

open CommonRoleRegularGraph (successors)
open Yulang.QuotientObservation471 (ReturnsUpToEquality)

def mixedGraphAlternate537 :=
  replaceNominalSuccessors537 mixedGraphTable537.graph 0 9 exactAltWire537.childTargets

theorem alternate_physical_self_edge_changes_but_the_scoped_return_does_not537 :
    (0 : Fin 5) ∉ successors mixedGraphTable537.graph 0 ∧
    (0 : Fin 5) ∈ successors mixedGraphAlternate537 0 ∧
    ∀ i, ReturnsUpToEquality mixedGraphAlternate537 i ↔
      ReturnsUpToEquality mixedGraphTable537.graph i := by
  have hit : checkOwnedAlternative537 withUncoveredAlternative537.current.ordinary
      1 (exactClass537 1) mixedGraphTable537 9 primaryEdges537 exactAltWire537 = true :=
    exact_ordinary_alternative_passes_but_wrong_row_target_and_equality_fail537.1
  obtain ⟨_,_,_,_,_,_,aligned⟩ :=
    original_alternative_receipt_uses_the_same_owner_and_every_real_operand537 hit
  have before : mixedGraphTable537.graph 0 = .nominal 9 (primaryEdges537.map Prod.snd) := rfl
  have closed : ∀ i, mixedGraphTable537.graph i ≠ .unresolved := by decide +kernel
  exact ⟨raw_child_graph_does_not_loop_back_to_the_first_original_parent537 0,by decide +kernel,
    every_scoped_return_is_invariant_for_an_aligned_alternate537 before aligned closed⟩

end Actual.Cyclic537
end Yulang.G21OriginalKind535
