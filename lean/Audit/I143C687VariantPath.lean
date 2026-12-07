import Yulang.I143VariantDecoder687
import Audit.I143C687FinalEntry

namespace Yulang.I143.C687.VariantAudit
open C683.LayoutAudit (actual a b declarative_top)
open C680.FreeAxisFamily (ar)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)

def hidden := ProductDependentAudit.unsupported
def double := NegativeAudit.shape (ar (.pair (.variant 55 (.pair a (.variant 56 a))) b) .top)
def shared := NegativeAudit.shape (ar (.pair b (.variant 55 a)) a)
def cross := ProductDependentAudit.extraMixed
def incompatible := NegativeAudit.shape (ar (.pair (.variant 55 (ar a a)) b) .top)

#guard [hidden,double,shared].all (fun r => (FinalCheckedEntry.run (actual r)).residual.isSome &&
  VariantPathResume.check (actual r) && (VariantPathResume.run (actual r)).alternatives.length == 1)
#guard [cross,incompatible].all (fun r =>
  !VariantPathResume.check (actual r) && (VariantPathResume.run (actual r)).residual.isSome)

def authored : Core.PresenceGeneration.TyTerm (Empty ⊕ Fin 2) :=
  .inter a (ar (.pair (.variant 55 (.pair a (.variant 56 a))) b) .top)
def parsed := VariantPathDecoder.direct authored
theorem read : parsed.isSome = true := by cbv
theorem source_literal : (parsed.get read).val.term = authored := (parsed.get read).property

theorem exact (i : Yulang.I142.C677.Input s) (ad : i.Admissible) (cert : VariantPathResume.check i = true)
    (out : Computation) : Declarative i out ↔ PipelineImage.Image (VariantPathResume.run i) out :=
  ⟨VariantPathResume.readback i cert out,PipelineImage.sound VariantPathResume.entry i ad out⟩

theorem typed (r : Core.PresenceGeneration.TyTerm (Empty ⊕ Fin 2)) : Declarative (actual r) (.top,Common.rowEmpty) :=
  declarative_top _

end Yulang.I143.C687.VariantAudit

#print axioms Yulang.I143.C687.VariantDomain.retarget
#print axioms Yulang.I143.C687.VariantDomain.at_port
#print axioms Yulang.I143.C687.VariantDomain.argument
#print axioms Yulang.I143.C687.VariantDomain.transfer
#print axioms Yulang.I143.C687.VariantDomain.envelope
#print axioms Yulang.I143.C687.VariantPathDecoder.scan
#print axioms Yulang.I143.C687.VariantPathDecoder.piece
#print axioms Yulang.I143.C687.VariantAudit.source_literal
#print axioms Yulang.I143.C687.VariantAudit.exact
#print axioms Yulang.I143.C687.VariantAudit.typed

#guard Yulang.I143.C687.VariantPathResume.covered
  (Yulang.I143.C683.LayoutAudit.actual Yulang.I143.C687.VariantAudit.hidden)
#guard (Yulang.I143.C687.VariantPathResume.final
  (Yulang.I143.C683.LayoutAudit.actual Yulang.I143.C687.VariantAudit.hidden)).alternatives.length == 1
#guard (Yulang.I143.C687.VariantPathResume.final
  (Yulang.I143.C683.LayoutAudit.actual Yulang.I143.C687.VariantAudit.cross)).residual.isSome
#print axioms Yulang.I143.C687.VariantPathResume.final_exact
