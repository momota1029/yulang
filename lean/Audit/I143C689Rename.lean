import Yulang.I143SymbolicRename689
import Audit.I143C689Alias

namespace Yulang.I143.C689.RenameAudit
open Yulang.I143.C687
open Yulang.I143.C689.SymbolicAudit (positive split expected observed_return observed_defer)
open SymbolicRename

def weaken : Fin 2 → Fin 3 := Fin.castAdd 1
theorem weaken_injective : Function.Injective weaken := by
  intro x y eq
  apply Fin.ext
  exact (congrArg (fun z : Fin 3 => z.val) eq)

theorem settled_preserved :
    SymbolicEntry.infer (input weaken positive) = .symbolic (alternative weaken expected) :=
  return_preserved weaken positive expected observed_return

theorem pending_preserved :
    SymbolicEntry.infer (input weaken split) = .deferred (input weaken split) := by
  rw [infer_natural weaken weaken_injective split,observed_defer]
  rfl

def collapse : Fin 2 → Fin 1 := fun _ => 0
def collapsed : SymbolicEntry.Alternative 1 := alternative collapse expected
theorem quotient_is_not_renaming :
    SymbolicEntry.infer (input collapse split) = .symbolic collapsed :=
  rfl

end Yulang.I143.C689.RenameAudit
#print axioms Yulang.I143.C689.SymbolicRename.ref_injective
#print axioms Yulang.I143.C689.SymbolicRename.return_preserved
#print axioms Yulang.I143.C689.SymbolicRename.return_reflected
#print axioms Yulang.I143.C689.SymbolicRename.infer_natural
#print axioms Yulang.I143.C689.SymbolicRename.residual_preserved
#print axioms Yulang.I143.C689.SymbolicRename.residual_pullback
#print axioms Yulang.I143.C689.SymbolicRename.valuation_pullback
#print axioms Yulang.I143.C689.RenameAudit.pending_preserved
#print axioms Yulang.I143.C689.RenameAudit.quotient_is_not_renaming
