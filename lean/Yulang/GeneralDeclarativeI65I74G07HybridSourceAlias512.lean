import Yulang.GeneralDeclarativeI65I74G07HybridBoundReach512

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open GeneralDeclarativeLowerKnown321 (Alias)
open GeneralDeclarativeHead320 (Models)
open GeneralNominalCommonBridge (Assignment)
open CommonNominalFullCarrier (Equivalent)

def HybridSourceAlias512 (s : Raw511) (a b : Nat) : Prop :=
  HybridBoundReach512 s a b ∧ HybridBoundReach512 s b a

theorem folded_alias_means_mutual_mixed_reach_and_no_new_semantic_assumption512
    (s : Raw511) (a b : Nat) :
    GeneralDeclarativeLowerKnown321.Alias (foldFlatRowsIntoBounds511 s) a b ↔ HybridSourceAlias512 s a b := by
  constructor
  · intro h
    induction h with
    | bounds first last =>
      exact ⟨(folded_bound_is_exactly_an_original_mixed_directed_path512 ..).mp first,
        (folded_bound_is_exactly_an_original_mixed_directed_path512 ..).mp last⟩
    | forward edge => exact ⟨.forward edge,.backward edge⟩
    | backward edge => exact ⟨.backward edge,.forward edge⟩
    | trans _ _ first last => exact ⟨.trans first.1 last.1,.trans last.2 first.2⟩
  · rintro ⟨first,last⟩
    exact .bounds ((folded_bound_is_exactly_an_original_mixed_directed_path512 ..).mpr first)
      ((folded_bound_is_exactly_an_original_mixed_directed_path512 ..).mpr last)

theorem original_raw_aliases_are_mixed_aliases_but_not_conversely_assumed512
    {s : Raw511} {a b : Nat} (same : GeneralDeclarativeLowerKnown321.Alias s a b) :
    HybridSourceAlias512 s a b := by
  induction same with
  | bounds first last => exact ⟨.ordinary first,.ordinary last⟩
  | forward edge => exact ⟨.forward edge,.backward edge⟩
  | backward edge => exact ⟨.backward edge,.forward edge⟩
  | trans _ _ first last => exact ⟨.trans first.1 last.1,.trans last.2 first.2⟩

theorem mixed_alias_always_preserves_the_same_value_in_every_original_fit512
    {s : Raw511} {a b : Nat} (same : HybridSourceAlias512 s a b) (m : Assignment)
    (fit : Models s m) : Equivalent (m a).1 (m b).1 :=
  ⟨every_original_fitting_assignment_respects_mixed_reachability512 same.1 m fit,
    every_original_fitting_assignment_respects_mixed_reachability512 same.2 m fit⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
