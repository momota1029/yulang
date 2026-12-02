import Yulang.GeneralDeclarativeI65I74SurfaceS1Canonical573
import Yulang.GeneralDeclarativeI65I74SurfaceS1SeedExact573

set_option maxRecDepth 15000
set_option maxHeartbeats 7500000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
namespace DuplicateRow573
open SurfaceA1Goal570.Positive Probe573 ProbeExact573 Canonical573

private def first : Child :=
  ⟨2,⟨⟨59,85⟩,sourceSlice seedFile ⟨59,85⟩⟩,.roleSignature⟩

def duplicateChild : Tape :=
  {seedTapeProbe with children := first :: seedTapeProbe.children}

theorem duplicating_a_child_preserves_two_way_coverage (e : Child) :
    e ∈ duplicateChild.children ↔
      OriginalPieceAt seedFile e.owner e.piece e.raw.span ∧
      e.raw.bytes = sourceSlice seedFile e.raw.span := by
  have inSeed : first ∈ seedTapeProbe.children := by
    change first ∈ first :: _
    exact List.mem_cons_self
  rw [← seed_probe_children_exact]
  simp only [duplicateChild,List.mem_cons]
  exact ⟨fun h => h.elim (fun eq => eq.symm ▸ inSeed) id, Or.inr⟩

theorem duplicating_a_child_preserves_both_round_trips :
    duplicateChild.rebuildStatements = some seedFile.statements ∧
    duplicateChild.rebuildBytes = seedFile.text.toUTF8.data.toList := by
  exact ⟨rfl,rfl⟩

theorem duplicating_a_child_violates_strict_order :
    ¬ duplicateChild.children.Pairwise (fun x y => x.order < y.order) := by
  intro h
  have mem : first ∈ seedTapeProbe.children := by
    change first ∈ first :: _
    exact List.mem_cons_self
  exact (Nat.lt_irrefl first.order) ((List.pairwise_cons.mp h).1 _ mem)

theorem duplicating_a_child_is_not_exact :
    ¬ ExactTape seedFile 10 seedCall duplicateChild :=
  fun h => duplicating_a_child_violates_strict_order h.childOrder

theorem any_exact_seed_tape_is_the_original_witness {t}
    (h : ExactTape seedFile 10 seedCall t) :
    t = seedTapeProbe :=
  exact_tape_unique h the_hand_addressed_seed_tape_satisfies_every_output_field

end DuplicateRow573
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
