import Yulang.GeneralDeclarativeI65I74MixedNativeFallbackFacts505
import Yulang.GeneralDeclarativeI65I74G06MixedFrameFixture500

set_option maxHeartbeats 12000000

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502.MixedFallbackFixture505
open GeneralDeclarativeWhere319 (Capture)
open G06Scope498.Fixture500

private def checkedNativeProjection505 : Bool :=
  let p := example500 .none
  match nativeTasksOfFixedMixedWires505 p.old.state.core p.old.root.demand.arguments
      declaration500.head headList500 with
  | none => false
  | some tasks => checkFixedNativeBundle505 p.old.state.core tasks

private def checkWithFallback505 (fallback : Nat → Capture) : Bool :=
  let p := example500 .none
  (readFixedMixedCapture505 p.old.state.core p.old.root.demand.arguments
    declaration500.head headList500 fallback).isSome

theorem native_feasibility_does_not_license_an_unchecked_ordinary_fallback505 :
    checkedNativeProjection505 = true ∧ checkWithFallback505 capture500 = true ∧
    checkWithFallback505 (fun _ => ⟨0,0,0⟩) = false := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

#print axioms chosen_native_table_has_exact_requested_binder_names505
#print axioms a_selected_native_binder_keeps_its_capture_under_any_fallback505
#print axioms all_chosen_native_leaves_are_supported_under_any_ordinary_fallback505
#print axioms a_feasible_fixed_native_phase_has_one_table_for_every_ordinary_fallback505
#print axioms failure_of_fixed_mixed_recheck_after_successful_native_phase_is_precisely_the_old_check505
#print axioms native_feasibility_does_not_license_an_unchecked_ordinary_fallback505

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502.MixedFallbackFixture505
