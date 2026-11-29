import Yulang.GeneralDeclarativeI65I74GeneratedMixedRoster506
import Yulang.GeneralDeclarativeI65I74G06MixedFrameFixture500

set_option maxHeartbeats 30000000

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502.OriginalMenuFixture506
open G06Scope498
open G06Scope498.Fixture500

private def explicitMixedMenu506 : List (List G06HeadWire499) :=
  [[.ordinary (.direct (.particular 2)),.native 3 4 0],
   [.ordinary (.direct (.structural (.binary 2 4 5
     (.capture (.refl 4) (.refl 4)) (.capture (.refl 5) (.refl 5))))),.native 3 4 8]]

private def explicitRun506 (i ord : Nat) : Bool :=
  (readOriginalMixedMenuAt506 (example500 .none) i ord declaration500 explicitMixedMenu506).isSome

theorem original_mixed_menu_keeps_real_roster_slots_and_can_skip_a_bad_fuel506 :
    explicitRun506 0 0 = true ∧ explicitRun506 0 1 = false ∧ explicitRun506 1 0 = false := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

private def generatedRun506 (alter : Perturbation500) (i ord : Nat) : Bool :=
  (readGeneratedMixedRoster506 (example500 alter) i ord declaration500).isSome

theorem generated_whole_native_menu_finds_original_actual_mixture_and_rejects_wrong_origins506 :
    generatedRun506 .none 0 0 = true ∧ generatedRun506 .issuer 0 0 = false ∧
      generatedRun506 .cross 0 0 = false ∧ generatedRun506 .none 0 1 = false := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

#print axioms fixed_mixed_menu_reads_exactly_one_feasible_list_from_the_supplied_menu506
#print axioms original_roster_mixed_menu_is_exact_for_the_original_cell_and_listed_wires506
#print axioms accepted_original_mixed_menu_has_original_deep_head_at_its_exact_roster_slot506
#print axioms accepted_original_mixed_menu_supplies_old_g05_at_its_exact_roster_slot506
#print axioms every_generated_alternative_is_whole_ordinary_or_native506
#print axioms generated_whole_native_alternatives_cover_every_old_scoped_positive506
#print axioms every_generated_whole_native_list_has_only_the_stated_alternatives506
#print axioms generated_lists_cover_every_old_whole_native_replay_with_the_same_capture506
#print axioms generated_mixed_roster_is_exact_for_the_old_whole_native_fragment506
#print axioms original_mixed_menu_keeps_real_roster_slots_and_can_skip_a_bad_fuel506
#print axioms generated_whole_native_menu_finds_original_actual_mixture_and_rejects_wrong_origins506

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502.OriginalMenuFixture506
