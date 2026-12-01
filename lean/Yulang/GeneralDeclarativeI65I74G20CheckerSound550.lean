import Yulang.GeneralDeclarativeI65I74G20FiniteTreeChecker550

namespace Yulang.I107FixedGoals550
open GeneralDeclarativeI65 (State)
open CommonRecursiveNominalIntervals
open Yulang.G21OriginalKind535

theorem a_fuel_bounded_nested_check_never_accepts_a_missing_crossing_or_fabricated_mode
    (s : State) (U : G20OrdinarySupply) (fuel : Nat) :
    (∀ c ob tree, inspectG20Tree s U fuel c ob tree = true → G20TreeMeaning s U c ob tree) ∧
    (∀ c key ar i ps xs ys tape, inspectG20Slots s U fuel c key ar i ps xs ys tape = true →
      G20SlotsMeaning s U c key ar i ps xs ys tape) ∧
    (∀ c obs trees, inspectG20Children s U fuel c obs trees = true →
      G20ObligationsMeaning s U c obs trees) := by
  induction fuel with
  | zero =>
    exact ⟨by intros; contradiction,by intros; contradiction,by intros; contradiction⟩
  | succ n ih =>
    obtain ⟨treeIH,slotsIH,childIH⟩ := ih
    refine ⟨?_,?_,?_⟩
    · intro c ob tr yes
      cases ob with
      | row a b =>
        cases tr with
        | rowLeaf w =>
          exact .row ((U.exact _ _ _).mp yes)
        | _ => cases yes
      | value l r =>
        cases l <;> cases r <;> cases tr <;> try (cases yes <;> done)
        case ordinary.ordinary.valueLeaf a b w =>
          exact .value ((U.exact _ _ _).mp yes)
        case nominal.nominal.nominal l xs r ys k tape =>
          have keys : l = k ∧ r = k := by
            by_cases same : l = k ∧ r = k
            · exact same
            · simp [inspectG20Tree,same] at yes
          obtain ⟨kl,kr⟩ := keys
          subst l; subst r
          cases reg : s.modes[k]? with
          | none => simp [inspectG20Tree,reg] at yes
          | some ps =>
            have run : inspectG20Slots s U n c k ps.length 0 ps xs ys tape = true := by
              simpa [inspectG20Tree,reg] using yes
            exact .nominal reg (slotsIH _ _ _ _ _ _ _ _ run)
    · intro c key ar i ps xs ys tape yes
      cases ps <;> cases xs <;> cases ys <;> cases tape <;> try (cases yes <;> done)
      case nil.nil.nil.nil => exact .nil c key ar i
      case cons.cons.cons.cons p ps a xs b ys st ts =>
        obtain ⟨st,trs⟩ := st
        simp only [inspectG20Slots,Bool.and_eq_true_iff,decide_eq_true_eq] at yes
        obtain ⟨⟨⟨rfl,mode⟩,checked⟩,tail⟩ := yes
        cases alloc : decomposeArgument (effectiveParameter c p) a b with
        | none => simp [alloc] at checked
        | some obs =>
          rw [alloc] at checked
          exact .cons (declaredAt_exact.mp mode) alloc (childIH _ _ _ checked) (slotsIH _ _ _ _ _ _ _ _ tail)
    · intro c obs ts yes
      cases obs <;> cases ts <;> try (cases yes <;> done)
      case nil.nil => exact .nil c
      case cons.cons ob rest t ts =>
        obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp yes
        exact .cons (treeIH _ _ _ first) (childIH _ _ _ tail)

theorem a_checked_finite_tree_comparison_holds_in_every_model_of_the_same_original_state
    (s : State) (U : G20OrdinarySupply) (m : GeneralDeclarativeI65.Model)
    (fit : GeneralDeclarativeI65.Fits s m) (n : Nat) (c : Bool) (ob : Obligation Nat) (t : G20Tree)
    (ok : inspectG20Tree s U n c ob t = true) :
    Obligation.Holds (GeneralDeclarativeWitnessFullIntervals357.ContextDerives s.modes m.assignment c)
      (GeneralDeclarativeWitnessFullIntervals357.rowPart m.assignment) ob :=
  each_nested_comparison_tree_proves_its_exact_model_obligation m fit
    ((a_fuel_bounded_nested_check_never_accepts_a_missing_crossing_or_fabricated_mode s U n).1 _ _ _ ok)

end Yulang.I107FixedGoals550
