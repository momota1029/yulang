import Yulang.I143AxesUpper680
import Yulang.I143ResidualStage680

/-! Alternate whole-input resumption using the multi-axis checker,
which accepts distinct rigid binder identities when actually present. -/
namespace Yulang.I143.C680.AxisResume

open Yulang.I143.C679
open CommonEffectFormula (Formula)
open CommonEffectRequestGeneration (Computation)

variable {s : Nat} {α : Type}

def prepare [DecidableEq α] (f : Formula s α) : Formula s α :=
  CompareHeads.pass (ComputationUpper.pass (CapturedBounds.pass
    (CompareHeads.pass (AxesUpper.pass
      (ComputationUpper.pass (CapturedBounds.pass (DeadChoices.pass f)))))))

theorem prepare_exact [DecidableEq α] (f : Formula s α) (e : α → Computation) :
    (prepare f).Holds e ↔ f.Holds e :=
  (CompareHeads.pass_exact inferInstance _ e).trans
    ((ComputationUpper.pass_exact _ e).trans
    ((CapturedBounds.pass_exact _ e).trans
    ((CompareHeads.pass_exact inferInstance _ e).trans
    ((AxesUpper.pass_exact inferInstance _ e).trans
    ((ComputationUpper.pass_exact _ e).trans
    ((CapturedBounds.pass_exact _ e).trans (DeadChoices.pass_exact _ e)))))))

def stage (s : Nat) : ResidualStage.Pass s :=
  ⟨prepare,prepare_exact⟩

abbrev resume (i : Yulang.I142.C677.Input s) := ResidualStage.resume (stage s) i
abbrev check (i : Yulang.I142.C677.Input s) := ResidualStage.check (stage s) i

end Yulang.I143.C680.AxisResume
