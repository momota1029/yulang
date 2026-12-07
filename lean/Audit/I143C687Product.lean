import Yulang.I143ProductDecoder687
import Audit.I143C687Compound

namespace Yulang.I143.C687.ProductAudit
open C683.LayoutAudit (actual a b declarative_top)
open C680.FreeAxisFamily (ar)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)

def right := CompoundAudit.reversed
def repeated := CompoundAudit.mixedNegative
def nested := NegativeAudit.shape (ar (.pair (.pair a a) (.pair b a)) .top)
def separate := NegativeAudit.shape (ar (.pair (.pair a b) (.pair b a)) (.base .bool))
def mixed := CompoundAudit.mixedSigned
def hidden := NegativeAudit.shape (ar (.pair (.variant 55 a) b) .top)

#guard [right,repeated,nested,separate].all (fun r =>
  (CompoundResume.run (actual r)).residual.isSome && ProductResume.check (actual r) &&
    (ProductResume.run (actual r)).alternatives.length == 1)
#guard [mixed,hidden].all (fun r =>
  !ProductResume.check (actual r) && (ProductResume.run (actual r)).residual.isSome)

def authoredTerm : Core.PresenceGeneration.TyTerm (Empty ⊕ Fin 2) :=
  .inter a (ar (.pair (.pair a a) (.pair b a)) .top)
def parsed := ProductDecoder.direct authoredTerm
theorem present : parsed.isSome = true := by cbv
theorem unchanged : (parsed.get present).val.term = authoredTerm := (parsed.get present).property
theorem bottom_keeps_all_pair_frames :
    (parsed.get present).val.pol true =
      .arrow (.pair (.pair .bottom .bottom) (.pair .bottom .bottom)) .empty .top .empty := rfl

theorem typed_before_recovery : Declarative (actual nested) (.top,Common.rowEmpty) :=
  declarative_top _

theorem genuine_nested_readback (cert : ProductResume.check (actual nested) = true) :
    PipelineImage.Image (ProductResume.run (actual nested)) (.top,Common.rowEmpty) :=
  ProductResume.readback _ cert _ typed_before_recovery

end Yulang.I143.C687.ProductAudit

#print axioms Yulang.I143.C687.ProductDomain.port_retarget
#print axioms Yulang.I143.C687.ProductDomain.not_port
#print axioms Yulang.I143.C687.ProductDomain.at_port
#print axioms Yulang.I143.C687.ProductDomain.argument
#print axioms Yulang.I143.C687.ProductDomain.monotone
#print axioms Yulang.I143.C687.ProductDomain.transfer
#print axioms Yulang.I143.C687.ProductDomain.exact_upper
#print axioms Yulang.I143.C687.ProductDomain.envelope
#print axioms Yulang.I143.C687.ProductDecoder.scan
#print axioms Yulang.I143.C687.ProductDecoder.piece
#print axioms Yulang.I143.C687.ProductResume.exact
#print axioms Yulang.I143.C687.ProductAudit.present
#print axioms Yulang.I143.C687.ProductAudit.unchanged
#print axioms Yulang.I143.C687.ProductAudit.bottom_keeps_all_pair_frames
#print axioms Yulang.I143.C687.ProductAudit.typed_before_recovery
#print axioms Yulang.I143.C687.ProductAudit.genuine_nested_readback
