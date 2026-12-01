import Yulang.GeneralDeclarativeI65I74G07PairMaterializationBound513

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open OpenTail414.FiniteClosure496 (product tabulate lookup closeTable via mem_product)

theorem tabulating_a_complete_supported_relation_returns_every_basis_pair513
    (names : List Nat) (g : Nat → Nat → Bool)
    (all : ∀ a ∈ names, ∀ b ∈ names, g a b = true) :
    tabulate names g = product names := by
  unfold tabulate
  apply List.filter_eq_self.mpr
  rintro ⟨a,b⟩ used
  have support := (mem_product names a b).mp used
  exact all a support.1 b support.2

theorem closing_a_complete_cartesian_table_keeps_every_basis_pair513
    (names pivots : List Nat) :
    closeTable names pivots (product names) = product names := by
  induction pivots with
  | nil => rfl
  | cons k remaining ih =>
    simp only [closeTable,ih]
    apply tabulating_a_complete_supported_relation_returns_every_basis_pair513
    intro a atA b atB
    have yes : lookup (product names) a b = true :=
      List.contains_iff_mem.mpr ((mem_product names a b).mpr ⟨atA,atB⟩)
    simp [via,yes]

theorem the_materialized_pair_square_bound_is_exact_for_a_complete_relation513
    (names : List Nat) :
    (materializeClosedPairs512 names (fun a b => names.contains a && names.contains b)).length =
      names.eraseDups.length * names.eraseDups.length := by
  have seed : tabulate names.eraseDups (fun a b => names.contains a && names.contains b) =
      product names.eraseDups := by
    apply tabulating_a_complete_supported_relation_returns_every_basis_pair513
    intro a ha b hb
    exact Bool.and_eq_true_iff.mpr
      ⟨List.contains_iff_mem.mpr (List.mem_eraseDups.mp ha),
       List.contains_iff_mem.mpr (List.mem_eraseDups.mp hb)⟩
  simp only [materializeClosedPairs512,seed,closing_a_complete_cartesian_table_keeps_every_basis_pair513,
    finite_cartesian_pair_support_has_exact_square_cardinality513]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
