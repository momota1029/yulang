import Yulang.I143DiagonalResume688
import Audit.I143C688Factored

namespace Yulang.I143.C688.DiagonalAudit
open Yulang.I143.C687
open C683.LayoutAudit (actual a b declarative_top)
open C680.FreeAxisFamily (ar)
abbrev T := Core.PresenceGeneration.TyTerm (Empty ⊕ Fin 2)
def original : T := .inter (ar a a) (ar b b)
def p := DiagonalField.parseMix true original
theorem yes : p.isSome = true := by cbv
theorem untouched : (p.get yes).piece.term = original := (p.get yes).source
theorem common_upper : (p.get yes).piece.cut = .arrow .bottom .empty .top .empty := rfl

#guard (FactoredResume.runActive (actual FactoredAudit.bothArrows)).residual.isSome
#guard DiagonalResume.checkActive (actual FactoredAudit.bothArrows) &&
  (DiagonalResume.runActive (actual FactoredAudit.bothArrows)).alternatives.length == 1
#guard !(DiagonalResume.checkActive (actual FactoredAudit.sameTagUnion)) &&
  (DiagonalResume.runActive (actual FactoredAudit.sameTagUnion)).residual.isSome

theorem actual_returns (cert : DiagonalResume.checkActive (actual FactoredAudit.bothArrows) = true) :
    PipelineImage.Image (DiagonalResume.runActive (actual FactoredAudit.bothArrows)) (.top,Common.rowEmpty) :=
  DiagonalResume.readActive _ cert _ (declarative_top _)

end Yulang.I143.C688.DiagonalAudit

#print axioms Yulang.I143.C688.SameArrowBarrier.forward_counterexample
#print axioms Yulang.I143.C688.DiagonalMeet.merge
#print axioms Yulang.I143.C688.DiagonalMeet.source
#print axioms Yulang.I143.C688.DiagonalField.mixedJoin
#print axioms Yulang.I143.C688.DiagonalResume.exact
#print axioms Yulang.I143.C688.DiagonalAudit.yes
#print axioms Yulang.I143.C688.DiagonalAudit.untouched
#print axioms Yulang.I143.C688.DiagonalAudit.common_upper
#print axioms Yulang.I143.C688.DiagonalAudit.actual_returns
