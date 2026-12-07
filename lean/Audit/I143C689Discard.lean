import Yulang.I143DiscardContinuation689
import Audit.I143C689Interval

namespace Yulang.I143.C689.DiscardAudit
open Yulang.I143.C687
open Yulang.I143.C689.SymbolicAudit (positive)
open CommonEffectRecursiveSource (Typing)
open Yulang.I141.C675 (Resolved)
open Common (Ty)

def source : Resolved 1 := .lam (.handler .all 0 (.request 2 (.lit .unit)) (.var 0) (.var 0))

theorem native_control_changed : source ≠ positive.ast := by
  intro eq
  have left : SymbolicEntry.readSites source = none := rfl
  have right : SymbolicEntry.readSites positive.ast = some ⟨2,0⟩ := rfl
  rw [eq,right] at left
  contradiction

theorem pure_for_every_family_type (v : Fin 2 → Ty) :
    Typing (SymbolicTyping.semantics positive.table v) [] source.embed
      (DiscardContinuation.displayedPure (v 0)) :=
  DiscardContinuation.matched_pure _ 2 0 71 (v 0) rfl rfl

end Yulang.I143.C689.DiscardAudit
#print axioms Yulang.I143.C689.DiscardContinuation.body_exact
#print axioms Yulang.I143.C689.DiscardContinuation.lambda_exact
#print axioms Yulang.I143.C689.DiscardContinuation.matched_pure
#print axioms Yulang.I143.C689.DiscardAudit.native_control_changed
#print axioms Yulang.I143.C689.DiscardAudit.pure_for_every_family_type
