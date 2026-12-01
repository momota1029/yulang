import Yulang.GeneralDeclarativeI65I74G20G21Composition551
import Yulang.GeneralDeclarativeI65I74G20ActualThreeLevelCertificate550

namespace Yulang.I107FixedGoals550
open GeneralDeclarativeI65 (visible)
open GeneralDeclarativeI65.I72 (SourcePrimitives)
open GeneralDeclarativeI65.I72.Checker408 (Problem Result)
open GeneralDeclarations (Declaration)

theorem a_missing_reordered_or_duplicated_g21_ordinal_cannot_pass_the_whole_checker551
    (rules : SourcePrimitives) (p : Problem) (r : Result)
    (K : PositiveK2Boundary p.state.core) (U : G21SlotSupply)
    (old : OldElectionBoundary rules) (candidate : Nat) (tape : List G21Cell)
    (d : Declaration) (atCandidate : (visible p.state.core p.root)[candidate]? = some d)
    (diff : tape.map (fun c => c.physical.ordinal) ≠ declaredWindowOrdinals p.state.core d) :
    checkG21Whole551 rules p r K U old candidate tape = false := by
  cases h : checkG21Whole551 rules p r K U old candidate tape with
  | false => rfl
  | true =>
    obtain ⟨_, d', atCandidate', _, ordinals, _, _⟩ :=
      (checkG21Whole551_exact rules p r K U old candidate tape).mp h
    have same := Option.some.inj (atCandidate'.symm.trans atCandidate)
    subst d'
    exact False.elim (diff ordinals)

theorem a_missing_reordered_or_duplicated_g20_ordinal_cannot_pass_the_whole_checker551
    (rules : SourcePrimitives) (p : Problem) (r : Result)
    (K : PositiveK2Boundary p.state.core) (U : G20OrdinarySupply)
    (old : OldElectionBoundary rules) (candidate : Nat) (tape : List G20WindowCell)
    (d : Declaration) (atCandidate : (visible p.state.core p.root)[candidate]? = some d)
    (diff : tape.map G20WindowCell.ordinal ≠ declaredWindowOrdinals p.state.core d) :
    checkG20Whole551 inspectFiniteG20 rules p r K U old candidate tape = false := by
  cases h : checkG20Whole551 inspectFiniteG20 rules p r K U old candidate tape with
  | false => rfl
  | true =>
    obtain ⟨_,d',atCandidate',_,ordinals,_,_⟩ :=
      (checkG20Whole551_exact inspectFiniteG20
        finite_nested_tree_check_is_exact_with_budget_computed_from_the_explicit_certificate
        rules p r K U old candidate tape).mp h
    have same := Option.some.inj (atCandidate'.symm.trans atCandidate)
    subst d'
    exact False.elim (diff ordinals)

namespace ThreeLevel
open Yulang.G20OriginalEnd534.ActualRawThree

theorem represented_original_nested_certificate_checks_at_the_computed_budget551 :
    inspectFiniteG20 s originalOrdinaryFacts20 true query20 complete20 = true := by
  apply (finite_nested_tree_check_is_exact_with_budget_computed_from_the_explicit_certificate
    s originalOrdinaryFacts20 true query20 complete20).mpr
  exact (a_fuel_bounded_nested_check_never_accepts_a_missing_crossing_or_fabricated_mode
    s originalOrdinaryFacts20 32).1 _ _ _
    the_actual_three_level_source_checks_all_crossings_but_not_an_omission_or_fabrication.1

end ThreeLevel
end Yulang.I107FixedGoals550
