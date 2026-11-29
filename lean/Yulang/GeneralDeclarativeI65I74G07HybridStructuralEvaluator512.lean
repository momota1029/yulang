import Yulang.GeneralDeclarativeI65I74G07HybridBoundEvaluator512

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeGraphRows321 (shapeOf observed)
open GeneralDeclarativeK2Graph321 (Descends)
open SplitEscape446 (writeNames flatEnd shapeChildren)
open OpenTail414.FiniteClosure496 (lookup Contained close_contained run_eq)

def mixedStructuralEdgeBit512 (s : Raw511) (startSite child : Nat) : Bool :=
  s.equations.any fun row =>
    mixedAliasBit512 s startSite row.left &&
      ((shapeOf row.right).map fun shape => shape.children.contains child).getD false

theorem the_mixed_edge_evaluator_uses_exactly_the_original_literal_shape_and_child512
    (s : Raw511) (startSite child : Nat) :
    mixedStructuralEdgeBit512 s startSite child = true ↔
      Descends (originalHybridView512 s) startSite child := by
  unfold mixedStructuralEdgeBit512 Descends originalHybridView512 observed
  simp only [List.any_eq_true,Bool.and_eq_true,mixed_alias_bit_is_exact_and_implies_model_equivalence512]
  constructor
  · rintro ⟨⟨author,code⟩,used,alias,read⟩
    cases data : shapeOf code with
    | none => simp [data] at read
    | some shape =>
      have atChild : child ∈ shape.children := by simpa [data,List.contains_iff_mem] using read
      exact ⟨shape,⟨author,alias,code,used,data⟩,atChild⟩
  · rintro ⟨shape,⟨author,alias,code,used,data⟩,hit⟩
    exact ⟨⟨author,code⟩,used,alias,by simpa [data,List.contains_iff_mem] using hit⟩

def originalMixedStructuralPool512 (s : Raw511) (site : Nat) : List Nat :=
  (site :: (mixedBoundPool512 s ++ s.equations.flatMap writeNames)).eraseDups

theorem a_nontrivial_direct_mixed_reachable_site_is_an_actual_generator_name512
    (s : Raw511) (a b : Nat) (distinct : a ≠ b) (has : HybridBoundReach512 s a b) :
    a ∈ mixedBoundPool512 s ∧ b ∈ mixedBoundPool512 s := by
  have bit := (mixed_directed_bit_decides_the_independent_original_source_relation512 s a b).mpr has
  have hit : mixedDirectedGraph512 s a b = true := by
    simpa [mixedDirectedBit512,beq_eq_false_iff_ne.mpr distinct] using bit
  have cover := every_original_mixed_bound_edge_stays_within_its_computed_pool512 s
  unfold mixedDirectedGraph512 at hit
  rw [run_eq cover] at hit
  exact close_contained cover (mixedBoundPool512 s) a b hit

theorem every_mixed_structural_edge_stays_in_the_finite_original_source_pool512
    (s : Raw511) (site : Nat) :
    Contained (mixedStructuralEdgeBit512 s) (originalMixedStructuralPool512 s site) := by
  intro a b checked
  obtain ⟨head,⟨src,rel,code,used,read⟩,child⟩ :=
    (the_mixed_edge_evaluator_uses_exactly_the_original_literal_shape_and_child512 s a b).mp checked
  have pointed (n : Nat) (present : n ∈ writeNames ⟨src,code⟩) : n ∈ originalMixedStructuralPool512 s site :=
    List.mem_eraseDups.mpr (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,used,present⟩)))
  refine ⟨?_,pointed b ?_⟩
  · by_cases eq : a = src
    · subst a
      exact pointed _ List.mem_cons_self
    · exact List.mem_eraseDups.mpr (List.mem_cons_of_mem _ (List.mem_append_left _
        (a_nontrivial_direct_mixed_reachable_site_is_an_actual_generator_name512 s a src eq rel.1).1))
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simpa [shapeChildren,read] using child))

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
