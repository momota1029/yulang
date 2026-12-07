import Yulang.I143OuterSymbolic689
import Audit.I143C689GroundBridge

namespace Yulang.I143.C689.OuterAudit
open Yulang.I143.C687
open Yulang.I143.C689.SymbolicAudit (positive split expected)
open OuterSymbolic

theorem actual_prevaluation :
    infer (s := 1) (.family positive) = .symbolic (exported expected) := rfl

theorem actual_split_preserved :
    infer (s := 1) (.family split) = .pendingFamily split := rfl

theorem old_entry_unchanged :
    infer (n := 2) (.closed GroundBridgeAudit.grounded) =
      .closed (Yulang.I142.C677.infer GroundBridgeAudit.grounded) := rfl

theorem template_in_output :
    (exported expected).template.parameter = 0 ∧
    (exported expected).template.result = 0 ∧
    (exported expected).template.latent.target.center = 0 ∧
    (exported expected).template.latent.target.declaration = 71 :=
  ⟨rfl,rfl,rfl,rfl⟩

end Yulang.I143.C689.OuterAudit
#print axioms Yulang.I143.C689.OuterSymbolic.legacy_exact
#print axioms Yulang.I143.C689.OuterSymbolic.return_exact
#print axioms Yulang.I143.C689.OuterSymbolic.uniform_characterisation
#print axioms Yulang.I143.C689.OuterSymbolic.source_scheme_exact
#print axioms Yulang.I143.C689.OuterSymbolic.same_parameter
#print axioms Yulang.I143.C689.OuterAudit.actual_prevaluation
#print axioms Yulang.I143.C689.OuterAudit.actual_split_preserved
#print axioms Yulang.I143.C689.OuterAudit.old_entry_unchanged
#print axioms Yulang.I143.C689.OuterAudit.template_in_output
