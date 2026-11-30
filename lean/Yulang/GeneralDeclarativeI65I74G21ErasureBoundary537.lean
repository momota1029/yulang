import Yulang.GeneralDeclarativeI65I74G21AlternativeQuotientInvariant537

set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537

open CommonRoleRegularGraph (Graph successors)
open Yulang.QuotientObservation471 (ReturnsUpToEquality Wire graphOf classOf
  checkOnCycle on_cycle_exact partition_check_exact checkPartition quotient_cycle_iff_returns_up_to_equality)

def unusedMask537 (site : NativeSiteWire537 2) : Option (List Bool) :=
  (readNativeSiteWire537 recursiveState537 positions537 site).map
    (fun out => out.args.map (fun a => decide (a.typed.parameter.variance = .unused)))

theorem both_original_parent_reads_mark_the_actual_recursive_edge_unused537 :
    unusedMask537 firstSite537 = some [false,true,true,false] ∧
    unusedMask537 secondSite537 = some [false,true,true,false] := by
  decide +kernel

/-- A comparison experiment only. This is not the declared K2 policy:
erase exactly the two slots marked unused from both verified parent rows. -/
def unusedErasedGraph537 : Graph 5 :=
  replaceNominalSuccessors537 (replaceNominalSuccessors537 mixedGraphTable537.graph 0 9 [2,4])
    1 9 [2,4]

def unusedErasedPartition537 : Wire 5 3 :=
  ⟨#v[0,0,1,1,2],#v[.nominal 9 [1,2],.scalar (groundColorCode537 .emptyEffect),
    .scalar (groundColorCode537 (.valueBase .int))]⟩

theorem deleting_unused_edges_changes_the_structural_return_answer537 :
    ReturnsUpToEquality mixedGraphTable537.graph 0 ∧ ¬ ReturnsUpToEquality unusedErasedGraph537 0 := by
  refine ⟨actual_source_backed_mixed_shape_returns_to_an_equal_observation_not_the_same_vertex537.1,?_⟩
  have valid : checkPartition unusedErasedGraph537 unusedErasedPartition537 = true := by decide +kernel
  have exact := partition_check_exact.mp valid
  have computed : checkOnCycle (graphOf unusedErasedPartition537)
      (classOf unusedErasedPartition537 0) = false := by decide +kernel
  intro returns
  have contrary := (on_cycle_exact (g := graphOf unusedErasedPartition537)
    (i := classOf unusedErasedPartition537 0)).mpr
    ((quotient_cycle_iff_returns_up_to_equality exact 0).mpr returns)
  rw [computed] at contrary
  cases contrary

end Yulang.G21OriginalKind535.Actual.Cyclic537
