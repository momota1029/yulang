import Yulang.GeneralDeclarativeI65I74FixedNativeBundle505
import Yulang.GeneralDeclarativeI65I74OrdinaryGuardFixtures504

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502.BundleFixture505
open PresenceNormalForm (Atom)
open CommonRecursiveNominalIntervals (Endpoint)
open NativeCenter503 (realProblem503)

private def bundleState505 : GeneralDeclarativeI65.State :=
  let s := realProblem503.old.state.core
  let letters : List (Atom Nat) := [
    .tyLe (.var 3) (.var 11),.tyLe (.var 11) (.var 3),
    .tyLe (.var 4) (.var 12),.tyLe (.var 12) (.var 4)]
  let previous := {s.current with ordinary := ⟨⟨letters,[]⟩,[]⟩}
  {s with current := previous}

private def fixedOrdinaryTask505 (binder key : Nat) : FixedNativeTask505 :=
  let t : Endpoint Nat := .ordinary (.var key)
  ⟨false,.var binder,t,t⟩

/-- Two separately realizable task receipts may not be bundled under one
capture when the same binder is used in both. This tests data-level
bundle sharing, not a claim about authored windows for these variables. -/
theorem individual_native_reads_do_not_imply_a_shared_bundle505 :
    checkFixedNativeBundle505 bundleState505 [fixedOrdinaryTask505 701 3] = true ∧
    checkFixedNativeBundle505 bundleState505 [fixedOrdinaryTask505 701 4] = true ∧
    checkFixedNativeBundle505 bundleState505 [fixedOrdinaryTask505 701 3,fixedOrdinaryTask505 701 4] = false ∧
    checkFixedNativeBundle505 bundleState505 [fixedOrdinaryTask505 701 3,fixedOrdinaryTask505 702 4] = true := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

#print axioms fixed_native_bundle_collects_the_exact_original_leaf_order505
#print axioms fixed_native_bundle_keeps_every_original_source_leaf505
#print axioms a_fixed_native_bundle_is_exactly_jointly_capturable505
#print axioms fixed_native_bundle_iff_one_capture_reads_each_task505
#print axioms fixed_authored_windows_share_one_capture_exactly_when_the_bundle_accepts505
#print axioms individual_native_reads_do_not_imply_a_shared_bundle505

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502.BundleFixture505
