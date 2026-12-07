import Yulang.I143CheckedMasked688
import Audit.I143C688MaskedRecord

namespace Yulang.I143.C688.MaskedResumeAudit
open Yulang.I143.C687
open C683.LayoutAudit (actual declarative_top a b)
open C680.FreeAxisFamily (ar)
open MaskedRecordAudit (fragment)

#guard (MaskedUniversalPiece.decode fragment).isSome
#guard !(MaskedUniversalPiece.decode (α := Empty) (MaskedUniversalPiece.body 55 (0 : Fin 2) 0)).isSome
#guard !(MaskedUniversalPiece.decode (α := Empty)
  (Core.PresenceGeneration.TyTerm.pair
    (.union (.variant 55 (ar a a)) (.variant 56 b)) b)).isSome
#guard (CheckedFinal.run (actual FactoredAudit.sameTagUnion)).residual.isSome
#guard MaskedResume.checkActive (actual FactoredAudit.sameTagUnion)
#guard !(MaskedResume.runActive (actual FactoredAudit.sameTagUnion)).residual.isSome
#guard (MaskedResume.runActive (actual FactoredAudit.sameTagUnion)).alternatives.length == 1

#guard CheckedMasked.covered (actual FactoredAudit.sameTagUnion)
#guard (CheckedMasked.run (actual FactoredAudit.sameTagUnion)).alternatives.length == 1
#guard !(CheckedMasked.run (actual FactoredAudit.sameTagUnion)).residual.isSome
#guard [VariantAudit.hidden,VariantAudit.cross,FactoredAudit.sameVariant,FactoredAudit.samePair,
  FactoredAudit.bothArrows,FactoredAudit.sameTagUnion].all (fun t =>
    let i := actual t
    CheckedMasked.covered i && (CheckedMasked.run i).alternatives.length == 1 &&
      !(CheckedMasked.run i).residual.isSome)
#guard (CheckedMasked.run EchoApply.missingFunction).alternatives.isEmpty &&
  !(CheckedMasked.run EchoApply.missingFunction).residual.isSome

theorem recovered (ok : MaskedResume.checkActive (actual FactoredAudit.sameTagUnion) = true) :
    PipelineImage.Image (MaskedResume.runActive (actual FactoredAudit.sameTagUnion)) (.top,Common.rowEmpty) :=
  MaskedResume.readActive _ ok _ (declarative_top _)

end Yulang.I143.C688.MaskedResumeAudit

#print axioms Yulang.I143.C688.MaskedUniversalPiece.baseBound
#print axioms Yulang.I143.C688.MaskedUniversalPiece.piece
#print axioms Yulang.I143.C688.MaskedUniversalPiece.decode
#print axioms Yulang.I143.C688.MaskedResume.exact
#print axioms Yulang.I143.C688.MaskedResume.pending_exact
#print axioms Yulang.I143.C688.MaskedResumeAudit.recovered
#print axioms Yulang.I143.C688.MaskedArrow.withMax
#print axioms Yulang.I143.C688.MaskedArrow.make
#print axioms Yulang.I143.C688.MaskedSelected.field_sample
#print axioms Yulang.I143.C688.MaskedSelected.arrow_sample
#print axioms Yulang.I143.C688.MaskedSelected.bound
#print axioms Yulang.I143.C688.MaskedSelected.decode
#print axioms Yulang.I143.C688.MaskedResume.required
#print axioms Yulang.I143.C688.MaskedResume.distinctJoin
#print axioms Yulang.I143.C688.MaskedResume.directMixed
#print axioms Yulang.I143.C688.CheckedMasked.exact
#print axioms Yulang.I143.C688.CheckedMasked.retains_pending
#print axioms Yulang.I143.C688.CheckedMasked.principal_criterion
