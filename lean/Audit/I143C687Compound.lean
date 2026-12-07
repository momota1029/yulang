import Yulang.I143CompoundDecoder687
import Audit.I143C687PipelineImage

namespace Yulang.I143.C687.CompoundAudit
open C683.LayoutAudit (actual a b declarative_top)
open C680.FreeAxisFamily (ar)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)

def prior := NegativeAudit.compoundDomain
def mixedNegative := NegativeAudit.shape (ar (.pair a a) .top)
def mixedSigned := NegativeAudit.shape (ar (.pair a b) a)
def reversed := NegativeAudit.shape (ar (.pair b a) .top)

#guard [prior].all (fun r =>
  (PipelineImage.run (actual r)).residual.isSome &&
    CompoundResume.check (actual r) && (CompoundResume.run (actual r)).alternatives.length == 1)
#guard [mixedNegative,mixedSigned,reversed].all (fun r =>
  !CompoundResume.check (actual r) && (CompoundResume.run (actual r)).residual.isSome)

def authoredTerm : Core.PresenceGeneration.TyTerm (Empty ⊕ Fin 2) := .inter a (ar (.pair a b) .top)
def parsed := CompoundDecoder.direct authoredTerm

theorem present : parsed.isSome = true := by cbv

theorem preserves : (parsed.get present).val.term = authoredTerm := (parsed.get present).property

theorem retained_pair :
    (parsed.get present).val.pol true = .arrow (.pair .bottom .bottom) .empty .top .empty := rfl

theorem typed_before_recovery : Declarative (actual prior) (.top,Common.rowEmpty) :=
  declarative_top _

theorem genuine_readback (cert : CompoundResume.check (actual prior) = true) :
    PipelineImage.Image (CompoundResume.run (actual prior)) (.top,Common.rowEmpty) :=
  CompoundResume.readback _ cert _ typed_before_recovery

end Yulang.I143.C687.CompoundAudit

#print axioms Yulang.I143.C687.CompoundDomain.first_retarget
#print axioms Yulang.I143.C687.CompoundDomain.pair_arg
#print axioms Yulang.I143.C687.CompoundDomain.bounds
#print axioms Yulang.I143.C687.CompoundDomain.transfer
#print axioms Yulang.I143.C687.CompoundDomain.exact_upper
#print axioms Yulang.I143.C687.CompoundDomain.envelope
#print axioms Yulang.I143.C687.CompoundDecoder.piece
#print axioms Yulang.I143.C687.CompoundResume.image_exact
#print axioms Yulang.I143.C687.CompoundAudit.present
#print axioms Yulang.I143.C687.CompoundAudit.preserves
#print axioms Yulang.I143.C687.CompoundAudit.retained_pair
#print axioms Yulang.I143.C687.CompoundAudit.typed_before_recovery
#print axioms Yulang.I143.C687.CompoundAudit.genuine_readback
