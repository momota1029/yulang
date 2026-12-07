import Yulang.I143CrossDecoder688
import Audit.I143C687VariantPath

namespace Yulang.I143.C688.CrossAudit
open Yulang.I143.C687
open C683.LayoutAudit (actual a b)
open C680.FreeAxisFamily (ar)
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)

#guard (VariantPathResume.final (actual VariantAudit.cross)).residual.isSome
#guard CrossDecoder.check (actual VariantAudit.cross) &&
  (CrossDecoder.run (actual VariantAudit.cross)).alternatives.length == 1
#guard !(CrossDecoder.check (actual VariantAudit.incompatible)) &&
  (CrossDecoder.run (actual VariantAudit.incompatible)).residual.isSome

def authored : Core.PresenceGeneration.TyTerm (Empty ⊕ Fin 2) :=
  .inter a (ar (.pair (.pair b a) a) (.variant 79 (.pair a b)))
def parsed := CrossDecoder.direct authored
theorem parsed_yes : parsed.isSome = true := by cbv
theorem exact_syntax : (parsed.get parsed_yes).val.term = authored := (parsed.get parsed_yes).property
theorem branch_bounds :
    (parsed.get parsed_yes).val.pol true =
      .arrow (.pair (.pair .bottom .bottom) .bottom) .empty (.variant 79 (.pair .top .top)) .empty := rfl

theorem actual_returns (cert : CrossDecoder.check (actual VariantAudit.cross) = true) :
    PipelineImage.Image (CrossDecoder.run (actual VariantAudit.cross)) (.top,Common.rowEmpty) :=
  CrossDecoder.readback _ cert _ (VariantAudit.typed _)

end Yulang.I143.C688.CrossAudit

#print axioms Yulang.I143.C688.CrossUpper.upper_only
#print axioms Yulang.I143.C688.CrossUpper.bounds
#print axioms Yulang.I143.C688.CrossUpper.outer
#print axioms Yulang.I143.C688.CrossDecoder.piece
#print axioms Yulang.I143.C688.CrossDecoder.exact
#print axioms Yulang.I143.C688.CrossAudit.parsed_yes
#print axioms Yulang.I143.C688.CrossAudit.exact_syntax
#print axioms Yulang.I143.C688.CrossAudit.branch_bounds
#print axioms Yulang.I143.C688.CrossAudit.actual_returns
