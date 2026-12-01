import Init

namespace Yulang.GeneralDeclarativeI65.I72.OriginalProjection528

inductive ProjectionLane528 where
  | required
  | optional
  | residual
  deriving DecidableEq, Repr

def ProjectionLane528.hidden (lane : ProjectionLane528) (label : Nat) : List Nat :=
  match lane with
  | .required | .optional => []
  | .residual => [label]

structure ProjectionWire528 where
  occurrence : List Nat
  declarationOrdinal : Nat
  argumentOrdinal : Nat
  outputOrdinal : Nat
  target : Nat
  outputName : Nat
  authoredEquation : Nat
  fieldBinder : Nat
  tailBinder : Nat
  label : Nat
  lane : ProjectionLane528
  hidden : List Nat
  lower : Nat
  center : Nat
  upper : Nat
  lowerField : Nat
  lowerTail : Nat
  upperField : Nat
  upperTail : Nat
  lowerIssuer : List Nat
  upperIssuer : List Nat
  deriving DecidableEq, Repr

end Yulang.GeneralDeclarativeI65.I72.OriginalProjection528
