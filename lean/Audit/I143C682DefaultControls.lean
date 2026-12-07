import Yulang.I143DefaultControls682
import Audit.I143C682Default

namespace Yulang.I143.C682.ControlAudit

open Common (Ty Subtype)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
open Yulang.Core.PresenceGeneration (Comp)
open C680.FreeAxisFamily (unitTy row localTy)

private abbrev zero := Common.rowEmpty

def sameShape : NestedRewrite.Shape 2 Empty :=
  .fn (.fn (.fn (.hole 0) .empty (.hole 0) .empty) .empty (.hole 0) .empty) .empty
    (.required false 1 (.hole 0)) .empty

theorem same_label_normal (out : Computation) :
    Declarative DefaultAudit.sameInput out ↔ Declarative (Actual.input 31 sameShape.encode) out := by
  change Declarative (Actual.input 31 DefaultAudit.sameLabelResponse) out ↔ _
  rw [Actual.family,Actual.family]
  apply forall_congr'
  intro ls
  let a := NestedEnvelope.eval ls ModularAudit.head
  have result := DefaultControls.concrete_same 1 (ls 0) (ls 1)
  let old := Common.arrow a zero (Common.recordDefault 1 (Common.required 1 (ls 0)) (ls 1)) zero
  let new := Common.arrow a zero (Common.required 1 (ls 0)) zero
  have shape1 : Subtype old new := C679.ArrowJoin.arrow_mono _ _ (Common.subtype_refl _) result.1
  have shape2 : Subtype new old := C679.ArrowJoin.arrow_mono _ _ (Common.subtype_refl _) result.2
  have forward : Subtype (Common.arrow new zero unitTy (row 31))
      (Common.arrow old zero unitTy (row 31)) :=
    C679.ArrowJoin.arrow_mono _ _ shape1 (Common.subtype_refl _)
  have backward : Subtype (Common.arrow old zero unitTy (row 31))
      (Common.arrow new zero unitTy (row 31)) :=
    C679.ArrowJoin.arrow_mono _ _ shape2 (Common.subtype_refl _)
  exact ⟨Common.subtype_trans forward,Common.subtype_trans backward⟩

theorem same_label_least (out : Computation) :
    Declarative DefaultAudit.sameInput out ↔ Comp.le Common.model (Actual.templateLeast 31 sameShape) out :=
  (same_label_normal out).trans (Actual.template_exact 31 sameShape out)

end Yulang.I143.C682.ControlAudit

#print axioms Yulang.I143.C682.DefaultControls.absent_flat
#print axioms Yulang.I143.C682.DefaultControls.concrete_absent
#print axioms Yulang.I143.C682.DefaultControls.same_field
#print axioms Yulang.I143.C682.DefaultControls.duplicate_at_zero
#print axioms Yulang.I143.C682.DefaultControls.concrete_same
#print axioms Yulang.I143.C682.ControlAudit.same_label_normal
#print axioms Yulang.I143.C682.ControlAudit.same_label_least
