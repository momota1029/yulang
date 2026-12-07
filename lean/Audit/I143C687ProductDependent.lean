import Yulang.I143ProductDependentDecoder687
import Audit.I143C687CycleEntry

namespace Yulang.I143.C687.ProductDependentAudit
open C683.LayoutAudit (actual a b declarative_top)
open C680.FreeAxisFamily (ar)
open Yulang.I142.C677 (Declarative)

def shared := ProductAudit.mixed
def extraMixed := NegativeAudit.shape (ar (.pair (.pair b a) a) (.variant 79 (.pair a b)))
def nested := NegativeAudit.shape (ar (.pair (.pair b a) a) (.variant 79 (.pair a (.base .bool))))
def contrary := NegativeAudit.shape (ar (.pair a b) (ar a a))
def unsupported := ProductAudit.hidden

#guard [shared,nested].all (fun r =>
  (ProductResume.run (actual r)).residual.isSome && ProductDependentResume.check (actual r) &&
    (ProductDependentResume.run (actual r)).alternatives.length == 1)
#guard [contrary,unsupported,extraMixed].all (fun r =>
  !ProductDependentResume.check (actual r) && (ProductDependentResume.run (actual r)).residual.isSome)

def authored : Core.PresenceGeneration.TyTerm (Empty ⊕ Fin 2) :=
  .inter a (ar (.pair a b) a)
def parsed := ProductDependentDecoder.direct authored
theorem present : parsed.isSome = true := by cbv
theorem preserved : (parsed.get present).val.term = authored := (parsed.get present).property
theorem distinct_endpoints :
    (parsed.get present).val.pol true = .arrow (.pair .bottom .bottom) .empty .top .empty := rfl

theorem source_checked (i : Yulang.I142.C677.Input s) (ad : i.Admissible)
    (cert : ProductDependentResume.check i = true) (out : CommonEffectRequestGeneration.Computation) :
    Declarative i out ↔ PipelineImage.Image (ProductDependentResume.run i) out :=
  ⟨ProductDependentResume.readback i cert out,PipelineImage.sound ProductDependentResume.entry i ad out⟩

theorem control_typed : Declarative (actual unsupported) (.top,Common.rowEmpty) := declarative_top _

end Yulang.I143.C687.ProductDependentAudit

#print axioms Yulang.I143.C687.ProductDependent.transfer
#print axioms Yulang.I143.C687.ProductDependent.envelope
#print axioms Yulang.I143.C687.ProductDependentDecoder.substituting
#print axioms Yulang.I143.C687.ProductDependentDecoder.piece
#print axioms Yulang.I143.C687.ProductDependentAudit.present
#print axioms Yulang.I143.C687.ProductDependentAudit.preserved
#print axioms Yulang.I143.C687.ProductDependentAudit.distinct_endpoints
#print axioms Yulang.I143.C687.ProductDependentAudit.source_checked
#print axioms Yulang.I143.C687.ProductDependentAudit.control_typed
