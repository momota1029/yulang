import Yulang.I143GroundProfile688
import Audit.I143C688MaskedPrincipal
import Audit.I143C688ClosedGround

namespace Yulang.I143.C688.GroundProfileAudit
open GroundProfile
open Yulang.I143.C687

#guard check [71,72]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 500000 in
theorem profile_ready : check [71,72] = true := by cbv

theorem alternate_authored_name (b : Yulang.Inference.Base) :
    DirectReceipt.checked (FixedSend.input (FiniteGroundFamilies.Class.key ⟨72,b⟩) (.base b)) = true :=
  member_checked _ profile_ready 72 (by decide) b

end Yulang.I143.C688.GroundProfileAudit

#print axioms Yulang.I143.C688.GroundProfile.member_checked
#print axioms Yulang.I143.C688.GroundProfile.ready_projection
#print axioms Yulang.I143.C688.GroundProfile.all_checked_projections_principal
#print axioms Yulang.I143.C688.GroundProfileAudit.profile_ready
#print axioms Yulang.I143.C688.GroundProfileAudit.alternate_authored_name
