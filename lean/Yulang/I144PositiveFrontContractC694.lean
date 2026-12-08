import Yulang.I144GroundHandlerDiagnosticsC693

/-! The frozen equality contract for a positive certificate. In particular,
failure to construct the certificate is not a rejection. -/
namespace Yulang.I144.C694
open C690.Fragment (Program F test)
open C690.Interface (Typed Valuation)
open Yulang.I142.C677 (Input Declarative)
open CommonEffectRequestGeneration (Computation)
open C693.GroundSchema (Root View safeHandlers)
open C693.GroundSchema.Plus (supported generate)

abbrev Positive (i : Input s) := {out : Computation // Declarative i out}

def frozenGround (i : Input s) (probe : Unit → Option (Positive i)) :
    View (Program.ground (n := n) i) :=
  if !safeHandlers i && test (Program.ground (n := n) i) && supported i then
    match probe () with
    | none => C693.GroundSchema.Plus.run (.ground i)
    | some _ =>
      match generate i with
      | none => C693.GroundSchema.Plus.run (.ground i)
      | some p => .guarded i p
  else C693.GroundSchema.Plus.run (.ground i)

def FrozenEquality : Prop :=
  ∀ {s n} (i : Input s) (probe : Unit → Option (Positive i)),
    frozenGround (n := n) i probe = C693.GroundSchema.Plus.run (.ground i)

end Yulang.I144.C694
