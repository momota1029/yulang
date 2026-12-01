import Yulang.GeneralDeclarativeI65I74G20CheckerSound550

namespace Yulang.I107FixedGoals550
open GeneralDeclarativeI65 (State)
open CommonRecursiveNominalIntervals
open Yulang.G21OriginalKind535 (Site declaredAt_exact)

theorem every_semantic_nested_comparison_certificate_passes_with_sufficient_finite_fuel
    {s : State} {U : G20OrdinarySupply} {c ob tree} (h : G20TreeMeaning s U c ob tree) :
    ∃ n, ∀ fuel, n ≤ fuel → inspectG20Tree s U fuel c ob tree = true := by
  refine G20TreeMeaning.rec
    (motive_1 := fun c ob tree _ => ∃ min, ∀ f, min ≤ f → inspectG20Tree s U f c ob tree = true)
    (motive_2 := fun c key arity i ps xs ys t _ => ∃ min, ∀ f, min ≤ f →
      inspectG20Slots s U f c key arity i ps xs ys t = true)
    (motive_3 := fun c obs ts _ => ∃ min, ∀ f, min ≤ f → inspectG20Children s U f c obs ts = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro c a b wire pf
    refine ⟨1,?_⟩
    intro f hf
    cases f with
    | zero => cases hf
    | succ f => exact (U.exact _ _ _).mpr pf
  · intro c a b wire pf
    refine ⟨1,?_⟩
    intro f hf
    cases f with
    | zero => cases hf
    | succ f => exact (U.exact _ _ _).mpr pf
  · intro c key ps xs ys t reg slot ih
    obtain ⟨n,ready⟩ := ih
    refine ⟨n+1,?_⟩
    intro f hf
    cases f with
    | zero => cases hf
    | succ f =>
      have done := ready f (Nat.le_of_succ_le_succ hf)
      simp [inspectG20Tree,reg,done]
  · intro c key arity i
    refine ⟨1,?_⟩
    intro f hf
    cases f with
    | zero => cases hf
    | succ f => rfl
  · intro c key arity i p ps a b xs ys crosses proofs tail mode allocation children rest childReady tailReady
    obtain ⟨n₁,first⟩ := childReady
    obtain ⟨n₂,last⟩ := tailReady
    refine ⟨max n₁ n₂+1,?_⟩
    intro f hf
    cases f with
    | zero => cases hf
    | succ f =>
      have size := Nat.le_of_succ_le_succ hf
      have useFirst := first f (Nat.le_trans (Nat.le_max_left _ _) size)
      have useLast := last f (Nat.le_trans (Nat.le_max_right _ _) size)
      have registry := declaredAt_exact.mpr mode
      simp [inspectG20Slots,registry,allocation,useFirst,useLast]
  · intro c
    refine ⟨1,?_⟩
    intro f hf
    cases f with
    | zero => cases hf
    | succ f => rfl
  · intro c ob rest tree trees hd tl headReady tailReady
    obtain ⟨n₁,first⟩ := headReady
    obtain ⟨n₂,last⟩ := tailReady
    refine ⟨max n₁ n₂+1,?_⟩
    intro f hf
    cases f with
    | zero => cases hf
    | succ f =>
      have size := Nat.le_of_succ_le_succ hf
      exact Bool.and_eq_true_iff.mpr
        ⟨first f (Nat.le_trans (Nat.le_max_left _ _) size),last f (Nat.le_trans (Nat.le_max_right _ _) size)⟩

theorem arbitrary_finite_tree_reading_is_exact_when_fuel_can_be_supplied
    (s : State) (U : G20OrdinarySupply) (c : Bool) (ob : Obligation Nat) (tree : G20Tree) :
    (∃ fuel, inspectG20Tree s U fuel c ob tree = true) ↔ G20TreeMeaning s U c ob tree := by
  constructor
  · rintro ⟨f,read⟩
    exact (a_fuel_bounded_nested_check_never_accepts_a_missing_crossing_or_fabricated_mode s U f).1 _ _ _ read
  · intro h
    obtain ⟨n,ready⟩ := every_semantic_nested_comparison_certificate_passes_with_sufficient_finite_fuel h
    exact ⟨n,ready n (Nat.le_refl _)⟩

end Yulang.I107FixedGoals550
