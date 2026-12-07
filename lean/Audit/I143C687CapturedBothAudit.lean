import Yulang.I143CapturedLocalElimination687
import Audit.I143C687FixedSendAudit

namespace Yulang.I143.C687.CapturedBothAudit
open CapturedBoth
open CapturedBothComparison (rawFlip rawOther)
open CapturedLocalElimination (joint wronglyShared)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Input Declarative)
open C680.FreeAxisFamily (row)
open Core.PresenceGeneration (extend)

def third : Nat := 104
def thirdPoint : Common.Occurrence := (third,[0])
def capture : Common.Row := row third

theorem admitted : input.Admissible := ⟨rfl,by decide⟩
theorem actual_value : Declarative input (witnessed capture) := two_uses capture

theorem shared_other_effect :
    (runResult capture (row flip)).2 thirdPoint ∧ (runResult capture (row other)).2 thirdPoint :=
  keeps_captured capture thirdPoint ⟨Directed.raw (n := 1) third,List.mem_cons_self,rfl⟩

theorem scoped_contrast :
    (runResult capture (row flip)).2 rawFlip ∧ ¬ (runResult capture (row other)).2 rawFlip ∧
      (runResult capture (row other)).2 rawOther ∧ ¬ (runResult capture (row flip)).2 rawOther :=
  CapturedBothComparison.exact_shared_and_distinct capture
    (CapturedBothComparison.no_wrong_key third rawFlip (by decide))
    (CapturedBothComparison.no_wrong_key third rawOther (by decide))

theorem early_outer_same (first second : Computation) :
    joint capture (row flip) (row other) first second ↔
      Core.PresenceGeneration.Comp.le Common.model (runResult capture (row flip)) first ∧
        Core.PresenceGeneration.Comp.le Common.model (runResult capture (row other)) second :=
  CapturedLocalElimination.outer_exact _ _ _ _ _

theorem generated_real : (Yulang.I142.C677.raw input).Holds (extend Empty.elim (witnessed capture)) :=
  generated_contains capture

end Yulang.I143.C687.CapturedBothAudit

#print axioms Yulang.I143.C687.CapturedBoth.run_at
#print axioms Yulang.I143.C687.CapturedBoth.use_at
#print axioms Yulang.I143.C687.CapturedBoth.two_uses
#print axioms Yulang.I143.C687.CapturedBoth.generated_contains
#print axioms Yulang.I143.C687.CapturedBothComparison.apply_exact
#print axioms Yulang.I143.C687.CapturedBothComparison.run_result
#print axioms Yulang.I143.C687.CapturedBothComparison.no_shared_fresh
#print axioms Yulang.I143.C687.CapturedBothComparison.exact_shared_and_distinct
#print axioms Yulang.I143.C687.CapturedLocalElimination.local_exact
#print axioms Yulang.I143.C687.CapturedLocalElimination.outer_exact
#print axioms Yulang.I143.C687.CapturedLocalElimination.sharing_loses
#print axioms Yulang.I143.C687.CapturedBothAudit.actual_value
#print axioms Yulang.I143.C687.CapturedBothAudit.scoped_contrast
#print axioms Yulang.I143.C687.CapturedBothAudit.early_outer_same
#print axioms Yulang.I143.C687.CapturedBothAudit.generated_real
