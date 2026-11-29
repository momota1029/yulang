import Yulang.GeneralDeclarativeI65I74FixedMixedHeadCapture505
import Yulang.GeneralDeclarativeI65I74G06MixedFrameFixture500

set_option maxHeartbeats 12000000

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502.FixedMixedFixture505
open G06Scope498
open G06Scope498.Fixture500

private def runMixed505 (alter : Perturbation500) (ws : List G06HeadWire499) : Bool :=
  let p := example500 alter
  (readFixedMixedCapture505 p.old.state.core p.old.root.demand.arguments declaration500.head ws capture500).isSome

/-- Real record and authored native branches accept one checked capture;
a damaged source route or the old supplied replay's insufficient fuel
does not yield a positive certificate. -/
theorem factored_native_capture_replays_the_real_mixed_record_and_nominal_fixture505 :
    runMixed505 .none headList500 = true ∧
    runMixed505 .issuer headList500 = false ∧
    runMixed505 .cross headList500 = false ∧
    runMixed505 .none [.ordinary (.direct (.particular 2)),.native 3 4 0] = false := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem genuine_fixed_mixed_fixture_supplies_both_g05_meanings_when_fitted505
    (ledger : SourceLedger502 (example500 .none)) (m : I72.Model)
    (fit : Fits (example500 .none).old.state m) :
    LocalVerdict502 ledger 0 0 declaration500 .rigidMatch ∧
    LocalModelEvidence502 ledger m 0 0 declaration500 .rigidMatch := by
  have cell := (site500 .none).original
  exact fixed_mixed_capture_packet_supplies_old_g05_meaning_in_both_forms505 ledger cell
    factored_native_capture_replays_the_real_mixed_record_and_nominal_fixture505.1 m fit

#print axioms capture_falls_back_only_when_the_binder_is_not_selected505
#print axioms the_fixed_mixed_capture_certificate_replays_the_actual_ordered_original_head505
#print axioms fixed_mixed_capture_packet_supplies_old_g05_meaning_in_both_forms505
#print axioms factored_native_capture_replays_the_real_mixed_record_and_nominal_fixture505
#print axioms genuine_fixed_mixed_fixture_supplies_both_g05_meanings_when_fitted505

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502.FixedMixedFixture505
