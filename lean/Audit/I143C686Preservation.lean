import Yulang.I143C686Preservation
import Audit.I143C686DeepSplit

namespace Yulang.I143.C686.PreservationAudit
open C682 C683 LayoutAudit DeepSplitAudit
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)

theorem admissible : (actual rooted).Admissible := ⟨rfl,by simp [actual,Actual.input,nest,Actual.decl]⟩

theorem exact_actual (confirmed : DeepSplit.check (actual rooted) = true) (out : Computation) :
    Declarative (actual rooted) out ↔
      ∃ a ∈ (DeepSplit.run (actual rooted)).alternatives,
        ∃ (rows : a.RParameters) (values : a.VParameters),
          Common.CompEquivalent (a.instantiate rows values) out :=
  Preservation.readback_exact 31 (nest rooted) admissible confirmed out

#guard (C685.StructuredAudit.positives ++ C685.UsedAudit.positives).all (fun p =>
  let i := actual p
  (C685.StructuredResume.run i).alternatives.length == 1 &&
  (DeepSplit.run i).alternatives.length == 1 && !(DeepSplit.check i))

end Yulang.I143.C686.PreservationAudit

#print axioms Yulang.I143.C686.Preservation.settled685
#print axioms Yulang.I143.C686.Preservation.settled684
#print axioms Yulang.I143.C686.Preservation.chosen_sound
#print axioms Yulang.I143.C686.Preservation.pending_unchanged
#print axioms Yulang.I143.C686.Preservation.rejected_unchanged
#print axioms Yulang.I143.C686.Preservation.handler_weakening
#print axioms Yulang.I143.C686.Preservation.readback_exact
#print axioms Yulang.I143.C686.PreservationAudit.exact_actual
