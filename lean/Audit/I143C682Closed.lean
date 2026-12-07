import Yulang.I143FixedTail682
import Audit.I143C682Default

namespace Yulang.I143.C682.ClosedAudit

open ModularEnvelope (Envelope template)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
open Yulang.Core.PresenceGeneration (Comp)
open C680.FreeAxisFamily (unitTy row)

private abbrev zero := Common.rowEmpty

def response : Envelope (Fin 2) :=
  (template ModularAudit.head).fn ((template (.hole 0)).defaultClosed 8) zero zero

def returned : Envelope (Fin 2) := response.fn (template (.fixed unitTy)) zero (row 31)

def expected : Computation := (returned.upper,zero)

theorem exact_frontier (out : Computation) :
    Declarative DefaultAudit.nextBoundary out ↔ Comp.le Common.model expected out := by
  refine (Actual.family 31 DefaultAudit.exactEmptyResponse out).trans ?_
  change (∀ ls, Common.Subtype (returned.value ls) out.1) ↔ _
  exact (returned.isLeastUpper out.1).trans ⟨fun h => ⟨h,Common.rowEmpty_le _⟩,fun h => h.1⟩

theorem least_typed : Declarative DefaultAudit.nextBoundary expected :=
  (exact_frontier expected).mpr (C679.LetEta.comp_refl expected)

end Yulang.I143.C682.ClosedAudit

#print axioms Yulang.I143.C682.FixedTail.head_own
#print axioms Yulang.I143.C682.FixedTail.source
#print axioms Yulang.I143.C682.FixedTail.target
#print axioms Yulang.I143.C682.FixedTail.finite_closed
#print axioms Yulang.I143.C682.FixedTail.concrete_closed
#print axioms Yulang.I143.C682.ModularEnvelope.Envelope.defaultClosed
#print axioms Yulang.I143.C682.ClosedAudit.exact_frontier
#print axioms Yulang.I143.C682.ClosedAudit.least_typed
