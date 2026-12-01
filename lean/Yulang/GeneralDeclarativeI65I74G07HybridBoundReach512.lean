import Yulang.GeneralDeclarativeI65I74G07C410FoldedRanks511

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open GeneralDeclarativeHead320 (Equation Models)
open GeneralDeclarativeBounds319 (Bound bound_sound)
open GeneralNominalCommonBridge (Assignment)
open CommonNominalFullCarrier (Subtype subtype_trans)

inductive HybridBoundReach512 (s : Raw511) : Nat → Nat → Prop where
  | ordinary : Bound s.normal a b → HybridBoundReach512 s a b
  | forward : (⟨a,.variable b⟩ : Equation) ∈ s.equations → HybridBoundReach512 s a b
  | backward : (⟨b,.variable a⟩ : Equation) ∈ s.equations → HybridBoundReach512 s a b
  | trans : HybridBoundReach512 s a b → HybridBoundReach512 s b c → HybridBoundReach512 s a c

private theorem original_bound_lifts_to_the_folded_intervals512
    {s : Raw511} {a b : Nat} (p : Bound s.normal a b) :
    Bound (foldFlatRowsIntoBounds511 s).normal a b := by
  induction p with
  | interval seen => exact .interval (List.mem_append_left _ seen)
  | constraint seen => exact .constraint seen
  | refl n => exact .refl n
  | trans _ _ before after => exact .trans before after

theorem folded_bound_is_exactly_an_original_mixed_directed_path512
    (s : Raw511) (a b : Nat) :
    Bound (foldFlatRowsIntoBounds511 s).normal a b ↔ HybridBoundReach512 s a b := by
  constructor
  · intro folded
    induction folded with
    | constraint seen => exact .ordinary (.constraint seen)
    | refl i => exact .ordinary (.refl i)
    | trans _ _ before after => exact .trans before after
    | @interval i j seen =>
      change (i,j) ∈ s.normal.intervals ++ s.equations.flatMap flatBounds511 at seen
      rcases List.mem_append.mp seen with original|new
      · exact .ordinary (.interval original)
      · obtain ⟨⟨k,e⟩,physical,what⟩ := List.mem_flatMap.mp new
        cases e <;> try contradiction
        next n =>
          change (i,j) ∈ [(k,n),(n,k)] at what
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at what
          rcases what with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact .forward physical
          · exact .backward physical
  · intro mixed
    induction mixed with
    | ordinary proof => exact original_bound_lifts_to_the_folded_intervals512 proof
    | @forward i j physical =>
      exact .interval (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨⟨i,.variable j⟩,physical,List.mem_cons_self⟩))
    | @backward j i physical =>
      exact .interval (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨⟨j,.variable i⟩,physical,List.mem_cons_of_mem _ List.mem_cons_self⟩))
    | trans _ _ before after => exact .trans before after

theorem every_original_fitting_assignment_respects_mixed_reachability512
    {s : Raw511} {a b : Nat} (mixed : HybridBoundReach512 s a b) (m : Assignment) (fit : Models s m) :
    Subtype (m a).1 (m b).1 := by
  induction mixed with
  | ordinary old => exact bound_sound m fit.1 old
  | @forward i j physical => exact (fit.2 (⟨i,.variable j⟩ : Equation) physical).1
  | @backward j i physical => exact (fit.2 (⟨j,.variable i⟩ : Equation) physical).2
  | trans _ _ before after => exact subtype_trans before after

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
