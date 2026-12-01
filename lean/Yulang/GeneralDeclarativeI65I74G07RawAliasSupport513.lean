import Yulang.GeneralDeclarativeI65I74G07ExactSparsePacketStorage513

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open OpenTail414 (allRawRows496 aliasNames496 initialProjectedAliases496 projectedAliasGraph496
  rawAliasGraph496 raw_alias_graph_exact496 alias_graph_is_contained496)
open OpenTail414.FiniteClosure496 (Graph run run_eq close_contained)

def rawAliasActualNames513 (s : Raw511) : List Nat :=
  (aliasNames496 s (allRawRows496 s)).eraseDups

theorem genuinely_distinct_raw_aliases_both_occur_in_the_actual_finite_alias_pool513
    (s : Raw511) (a b : Nat) (apart : a ≠ b) (yes : rawAliasGraph496 s a b = true) :
    a ∈ rawAliasActualNames513 s ∧ b ∈ rawAliasActualNames513 s := by
  let t := allRawRows496 s
  let pool := aliasNames496 s t
  let g := initialProjectedAliases496 s t
  have hit : run pool g a b = true := by
    simpa [rawAliasGraph496,projectedAliasGraph496,t,pool,g,apart] using yes
  have cover := alias_graph_is_contained496 s t
  rw [run_eq cover] at hit
  obtain ⟨first,last⟩ := close_contained cover pool a b hit
  exact ⟨List.mem_eraseDups.mpr first,List.mem_eraseDups.mpr last⟩

theorem two_actual_raw_aliases_agree_on_every_pool_alias_test513
    (s : Raw511) (a b : Nat) (linked : GeneralDeclarativeLowerKnown321.Alias s a b) :
    rawAliasGraph496 s a = rawAliasGraph496 s b := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [raw_alias_graph_exact496,raw_alias_graph_exact496]
  exact ⟨fun h => .trans (GeneralDeclarativeLowerKnown321.alias_symm linked) h,
    fun h => .trans linked h⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
