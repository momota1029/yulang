import Yulang.GeneralDeclarativeI65I74FixedMixedNoFallback506
import Yulang.GeneralDeclarativeI65I74G06MixedFrameFixture500

set_option maxHeartbeats 26000000

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502.NoFallbackFixture506
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern)
open G06Scope498
open G06Scope498.Fixture500

private def structuralWire506 (rev : Nat) : G06HeadWire499 :=
  .ordinary (.direct (.structural (.binary 2 4 5
    (.capture (.refl 4) (.refl rev)) (.capture (.refl 5) (.refl 5)))))

private def structuralRun506 (rev : Nat) : Bool :=
  let p := example500 .none
  (readFixedMixedWithoutFallback506 p.old.state.core p.old.root.demand.arguments declaration500.head
    [structuralWire506 rev,.native 3 4 8]).isSome

theorem real_record_structural_paths_and_native_fuel_replay_without_fallback506 :
    structuralRun506 4 = true ∧ structuralRun506 41 = false := by
  exact ⟨by decide +kernel,by decide +kernel⟩

private def frozenFixtureState506 (mutualBounds : Bool) : GeneralDeclarativeI65.State :=
  let s := (example500 .none).old.state.core
  let old := s.current.ordinary
  let intervals := [(501,503),(503,505)] ++
    (if mutualBounds then [(505,503),(503,501)] else [])
  let adjusted : GeneralDeclarativeHead320.State :=
    { old with
      normal := {old.normal with intervals := intervals ++ old.normal.intervals}
      equations := [⟨40,.variable 501⟩,⟨40,.variable 505⟩,⟨40,.variable 503⟩] ++ old.equations }
  { s with current := {s.current with ordinary := adjusted} }

private def rootOrd506 : Capture := ⟨40,40,40⟩
private def frozenWire506 : G06HeadWire499 :=
  .ordinary (.endpoints (.particular 0) (.particular 1))
private def centerWire506 : G06HeadWire499 :=
  .ordinary (.direct (.particular 2))

private def oldFrozenCapture506 (n : Nat) : Capture :=
  if n=14 then ⟨501,503,505⟩ else capture500 n

private def frozenMixedChoice506 (mutualBounds forceCenter : Bool) : Option Nat :=
  let s := frozenFixtureState506 mutualBounds
  let as := if forceCenter then [rootOrd506,rootOrd506,rootNative500] else [rootOrd506,rootNative500]
  let ps := if forceCenter then [.var 14,.var 14,nativeHead500] else [.var 14,nativeHead500]
  let ws := if forceCenter then [frozenWire506,centerWire506,.native 3 4 8]
            else [frozenWire506,.native 3 4 8]
  (readFixedMixedWithoutFallback506 s as ps ws).map (fun p => (p.capture 14).center)

theorem free_frozen_center_uses_lower_but_a_separately_forced_center_is_retained506 :
    checkG06MixedHeadList499 (frozenFixtureState506 true) oldFrozenCapture506
      [rootOrd506,rootNative500] [.var 14,nativeHead500] [frozenWire506,.native 3 4 8] = true ∧
    frozenMixedChoice506 true false = some 501 ∧ frozenMixedChoice506 true true = some 503 ∧
    frozenMixedChoice506 false false = none := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

#print axioms original_structural_success_recovers_all_ordered_claims506
#print axioms original_structural_forest_success_recovers_all_ordered_claims506
#print axioms accepted_original_equation_recovers_all_literal_keys506
#print axioms old_frozen_reads_are_forced_in_the_requested_mode506
#print axioms old_frozen_reads_many_are_forced_in_the_requested_mode506
#print axioms every_frozen_name_has_forced_lower_and_upper_keys506
#print axioms old_frozen_argument_remains_valid_with_lower_as_center506
#print axioms accepted_ordinary_head_recovers_all_forced_keys_and_frozen_bounds506
#print axioms ordinary_head_acceptance_is_preserved_by_forced_keys_and_frozen_checks506
#print axioms mixed_ordinary_success_recovers_all_forced_keys_and_all_frozen_bounds506
#print axioms original_mixed_ordinary_checks_follow_preserved_forced_keys_and_frozen_tests506
#print axioms ordinary_forced_capture_reproduces_every_consistent_claim506
#print axioms an_unforced_center_is_its_recovered_lower_key506
#print axioms fixed_mixed_search_has_exact_original_feasibility_without_any_fallback506
#print axioms real_record_structural_paths_and_native_fuel_replay_without_fallback506
#print axioms free_frozen_center_uses_lower_but_a_separately_forced_center_is_retained506

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502.NoFallbackFixture506
