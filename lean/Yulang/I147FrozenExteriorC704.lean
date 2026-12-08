import Yulang.I147SourceScopedChoiceC704

/-! I-147 one fixed exterior. Freeze this module with the three
statements in I147FrozenStatementsC704. The caller enters only a
resolved program and does not supply a scheme, model, solution,
or proof of successful inference. -/
namespace Yulang.I147.C704.Fixed

open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Outcome Residual Typed Valuation)
open Yulang.I144.C690.Rejection (deferred_models)
open Yulang.I146.C700.Certified (prepare negative negative_models)
open CommonEffectRequestGeneration (Computation)

/-- Source-only decision: the old resolved grammar and the proved,
narrow constructor scopes. This is not a decision by generation,
checking an answer, or running a solver. -/
def accepts (p : Program s n) : Bool :=
  Yulang.I144.C690.Fragment.test p && selectable p

def FPrime (p : Program s n) : Prop := accepts p = true

instance (p : Program s n) : Decidable (FPrime p) :=
  inferInstanceAs (Decidable (accepts p = true))

/-- The actual initial step emits the still live source residual. -/
def begin (p : Program s n) : Outcome p := prepare p

/-- An exact checked choice is published only inside the declared
source scope. Refutation is independent of a failed readback.
Other deferred inputs keep precisely the packet that arrived. -/
def resume (p : Program s n) (incoming : Outcome p) : Outcome p :=
  match incoming with
  | .deferred r =>
    if knownFalse : negative p = true then .rejected (negative_models p knownFalse)
    else if accepts p then
      match checkedChoice p with
      | some certified => .returned [certified.scheme]
      | none => .deferred r
    else .deferred r
  | decided => decided

/-- The single frozen entry consumes exactly its own initial output. -/
def run (p : Program s n) : Outcome p := resume p (begin p)

end Yulang.I147.C704.Fixed
