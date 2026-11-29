import Yulang.GeneralDeclarativeI65I74G07ExactMaterializedRawRead512

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open OpenTail414.FiniteClosure496 (Graph product tabulate closeTable lookup via)
open OpenTail414 (boundNames496 allRawRows496 aliasNames496 rawStructuralPool496)

theorem finite_cartesian_pair_support_has_exact_square_cardinality513 (names : List Nat) :
    (product names).length = names.length * names.length := by
  have rows (first last : List Nat) :
      (first.flatMap fun a => last.map fun b => (a,b)).length = first.length * last.length := by
    induction first with
    | nil => simp
    | cons a tl ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,ih,Nat.add_mul,
        Nat.one_mul]
      omega
  exact rows names names

theorem tabulation_retains_at_most_one_cartesian_basis_of_pairs513 (names : List Nat) (g : Graph) :
    (tabulate names g).length ≤ names.length * names.length := by
  rw [← finite_cartesian_pair_support_has_exact_square_cardinality513]
  exact List.length_filter_le ..

theorem finite_closure_retains_no_more_pairs_than_the_seeded_support_square513
    (names pivots : List Nat) (seed : List (Nat × Nat))
    (fits : seed.length ≤ names.length * names.length) :
    (closeTable names pivots seed).length ≤ names.length * names.length := by
  cases pivots with
  | nil => exact fits
  | cons p ps => exact tabulation_retains_at_most_one_cartesian_basis_of_pairs513 names _

theorem materialized_pairs_are_bounded_by_the_number_of_distinct_actual_names_squared513
    (names : List Nat) (g : Graph) :
    (materializeClosedPairs512 names g).length ≤ names.eraseDups.length * names.eraseDups.length :=
  finite_closure_retains_no_more_pairs_than_the_seeded_support_square513 _ _ _
    (tabulation_retains_at_most_one_cartesian_basis_of_pairs513 _ _)

theorem original_raw_alias_cells_are_bounded_by_its_own_distinct_raw_alias_names513 (s : Raw511) :
    (materializedOriginalRawAliasPairs512 s).length ≤
      (aliasNames496 s (allRawRows496 s)).eraseDups.length *
        (aliasNames496 s (allRawRows496 s)).eraseDups.length :=
  materialized_pairs_are_bounded_by_the_number_of_distinct_actual_names_squared513 _ _

theorem two_historical_explicit_pair_tables_have_a_separate_support_square_bound513
    (s : Raw511) (anchor : Nat) :
    let t := buildMaterializedOriginalTables512 s anchor
    t.boundPairs.length + t.tracePairs.length ≤
      (mixedBoundPool512 s).eraseDups.length * (mixedBoundPool512 s).eraseDups.length +
      (originalMixedStructuralPool512 s anchor).eraseDups.length *
        (originalMixedStructuralPool512 s anchor).eraseDups.length := by
  exact Nat.add_le_add
    (materialized_pairs_are_bounded_by_the_number_of_distinct_actual_names_squared513 _ _)
    (materialized_pairs_are_bounded_by_the_number_of_distinct_actual_names_squared513 _ _)

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
