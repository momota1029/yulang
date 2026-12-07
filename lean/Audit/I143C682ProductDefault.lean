import Yulang.I143EnvelopeProducts682
import Audit.I143C682Default

namespace Yulang.I143.C682.ProductDefault

open ModularEnvelope (Envelope template)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Input Declarative)
open Yulang.Core.PresenceGeneration (Comp)
open C680.FreeAxisFamily (ar localTy unitTy row)

private abbrev zero := Common.rowEmpty

def response : Actual.Response :=
  .pair (.variant 4 (.recordDefault 8 (.required 1 (localTy 0)) (localTy 1))) (ar (localTy 0) (localTy 1))

def actual : Input 1 := Actual.input 31 response

def shape : Envelope (Fin 2) :=
  (ModularAudit.fields.variant 4).pair (template (.fn (.hole 0) zero (.hole 1) zero))

def returned : Envelope (Fin 2) := shape.fn (template (.fixed unitTy)) zero (row 31)

def expected : Computation := (returned.upper,zero)

theorem exact_least (out : Computation) :
    Declarative actual out ↔ Comp.le Common.model expected out := by
  change Declarative (Actual.input 31 response) out ↔ _
  refine (Actual.family 31 response out).trans ?_
  change (∀ ls, Common.Subtype (returned.value ls) out.1) ↔ _
  exact (returned.isLeastUpper _).trans ⟨fun h => ⟨h,Common.rowEmpty_le _⟩,fun h => h.1⟩

/-! Scope control: the new existence theorem is not taken to mean the
current compiled recognizer traverses a pair to find a default. -/
#guard (DefaultResume.resume actual).alternatives.isEmpty
#guard (DefaultResume.resume actual).residual.isSome

end Yulang.I143.C682.ProductDefault

#print axioms Yulang.I143.C682.ModularEnvelope.Envelope.pair
#print axioms Yulang.I143.C682.ModularEnvelope.Envelope.variant
#print axioms Yulang.I143.C682.ProductDefault.exact_least
