import Yulang.I142ResolvedCore677

namespace Yulang.I142.C677.ExtraControls

open Yulang.I141.C675 (Resolved)
open CommonEffectRequestGeneration (Declaration)

set_option maxHeartbeats 10000000
set_option maxRecDepth 8000

private def operation (key : Nat) : Declaration Empty :=
  ⟨0, key, [], .base .unit, .base .bool⟩
private def pureGate (b : Inference.Base) : External :=
  ⟨.arrow (.base b) .empty (.base b) .empty, []⟩

private def wraps (k j : Nat) (mask : CommonEffectRequestGeneration.Permission) (op : Nat) :
    Input 1 :=
  ⟨[operation k, operation j], [pureGate .bool],
    .app (.var 0) (.handler mask op (.request 0 (.lit .unit)) (.var 0) (.lit .bool))⟩

private def works (input : Input 1) := !(infer input).alternatives.isEmpty
private def rejects (input : Input 1) :=
  match infer input with
  | .rejected => true
  | _ => false

private def tryKeys (k j : Nat) : Bool :=
  works (wraps k j .all 0) &&
  works (wraps k j (.only [k]) 0) &&
  rejects (wraps k j (.only [j]) 0) &&
  rejects (wraps k j .all 1)

#guard tryKeys 19 23
#guard tryKeys 23 19
#guard tryKeys 0 100
#guard tryKeys 100 0

private def fromContext (heads : List Nat) (handle : Bool) : Input 1 :=
  let bound : Resolved 1 := .letE (.var 1) (.lit .unit)
  let arg := if handle then
    Resolved.handler .all 0 bound (.lit .unit) (.lit .unit)
  else bound
  ⟨[operation 19, operation 23], [pureGate .unit, ⟨.base .int, heads⟩],
    .app (.var 0) arg⟩

#guard works (fromContext [] false)
#guard rejects (fromContext [19] false)
#guard works (fromContext [19] true)
#guard rejects (fromContext [19, 23] true)
#guard rejects (fromContext [23] true)

end Yulang.I142.C677.ExtraControls
