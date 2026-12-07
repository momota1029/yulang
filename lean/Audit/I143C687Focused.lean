import Yulang.I143FreshVariantBound687
import Yulang.I143MixedFamilyLimits687
import Yulang.I143IndependentResult687
import Yulang.I143MixedCellDecoder687
import Yulang.I143MixedColumns687
import Yulang.I143MixedResume687
import Yulang.I143TopDependentBound687
import Yulang.I143TopCellDecoder687
import Yulang.I143CertifiedColumns687
import Yulang.I143CertifiedCellResume687
import Yulang.I143RepeatedSpine687
import Yulang.I143SpineEnvelope687
import Yulang.I143RepeatedSpineDecoder687
import Yulang.I143DeferredReceipt687
import Yulang.I143EchoApply687
import Yulang.I143EchoControls687
import Yulang.I143LiteralCallReject687
import Yulang.I143SharedStrip687
import Yulang.I143StripCondition687
import Yulang.I143DirectReceipt687
import Yulang.I143OneWeakening687
import Yulang.I143FixedSend687
import Yulang.I143CapturedBoth687
import Yulang.I143CapturedBothComparison687
import Yulang.I143CapturedLocalElimination687
import Yulang.I143ClauseBudget687
import Yulang.I143NegativeTemplate687
import Yulang.I143NegativeTransfer687
import Yulang.I143NegativeDecoder687
import Yulang.I143CapturedReadback687
import Yulang.I143Subsumption687
import Yulang.I143CheckedImage687
import Yulang.I143PipelineImage687
import Yulang.I143ScopedPrincipality687
import Yulang.I143CompoundDomain687
import Yulang.I143CompoundDecoder687
import Yulang.I143ProductDomain687
import Yulang.I143ProductDecoder687
import Yulang.I143CycleEntry687
import Yulang.I143ProductDependent687
import Yulang.I143ProductDependentDecoder687
import Yulang.I143FinalCheckedEntry687

import Audit.I143C687VariantBound
import Audit.I143C687MixedResume
import Audit.I143C687TopDependent
import Audit.I143C687Spine
import Audit.I143C687Echo
import Audit.I143C687LiteralReject
import Audit.I143C687StripAndOne
import Audit.I143C687FixedSendAudit
import Audit.I143C687CapturedBothAudit
import Audit.I143C687ClauseBudgetAudit
import Audit.I143C687NegativeTemplate
import Audit.I143C687CapturedReadback
import Audit.I143C687CheckedImage
import Audit.I143C687PipelineImage
import Audit.I143C687ScopedPrincipality
import Audit.I143C687Compound
import Audit.I143C687Product
import Audit.I143C687CycleEntry
import Audit.I143C687ProductDependent
import Audit.I143C687FinalEntry

import Yulang.I143VariantDomain687
import Yulang.I143VariantDecoder687
import Audit.I143C687VariantPath

/-! Public focused root for cycle 687. This is not the whole project audit. -/
namespace Yulang.I143.C687.Cycle687Focused
open C683.LayoutAudit (actual)
open FinalCheckedEntry (checked run)

#guard (run EchoApply.input).alternatives.length == 1
#guard (run EchoApply.missingFunction).alternatives.isEmpty && !(run EchoApply.missingFunction).residual.isSome
#guard checked (actual ProductDependentAudit.shared) && (run (actual ProductDependentAudit.shared)).alternatives.length == 1
#guard !(checked (actual ProductDependentAudit.unsupported)) && (run (actual ProductDependentAudit.unsupported)).residual.isSome

#guard VariantPathResume.covered (actual VariantAudit.hidden) &&
  (VariantPathResume.final (actual VariantAudit.hidden)).alternatives.length == 1
#guard (VariantPathResume.final (actual VariantAudit.cross)).residual.isSome

end Yulang.I143.C687.Cycle687Focused

#print axioms Yulang.I143.C687.FinalCheckedEntry.exact
#print axioms Yulang.I143.C687.FinalCheckedEntry.pending
#print axioms Yulang.I143.C687.CycleEntry.principal_criterion
#print axioms Yulang.I143.C687.FinalCheckedAudit.keeps_both
#print axioms Yulang.I143.C687.ProductDomain.exact_upper
#print axioms Yulang.I143.C687.ProductDependent.envelope
#print axioms Yulang.I143.C687.DeferredReceipt.checked_readback
#print axioms Yulang.I143.C687.ScopedPrincipalityAudit.fixed_send_principal
#print axioms Yulang.I143.C687.EchoAudit.actual_return_witness
#print axioms Yulang.I143.C687.VariantPathResume.final_exact
#print axioms Yulang.I143.C687.VariantDomain.at_port
