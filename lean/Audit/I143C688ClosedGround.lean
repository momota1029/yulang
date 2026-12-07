import Yulang.I143ClosedGroundMenu688
import Audit.I143C688GroundLink

namespace Yulang.I143.C688.ClosedGroundAudit
open Yulang.I143.C687
open Yulang.I142.C677 (infer)
open SymbolicGroundLink (project)
open SymbolicAudit (authored second)
open GroundLinkAudit (scheme)

def valuations : List Yulang.Inference.Base := [.int,.str,.bool,.unit]

#guard valuations.all (fun a => valuations.all fun b =>
  let e : Fin 2 → Yulang.Inference.Base := fun k => if k = 0 then a else b
  match project authored [second] e with
  | none => false
  | some i => DirectReceipt.checked i && !(infer i).residual.isSome && (infer i).alternatives.length == 1)

theorem all_ground_valuations (v : Fin 2 → Yulang.Inference.Base) :
    DirectReceipt.checked (FiniteGroundFamilies.groundInput v (SymbolicGroundLink.menu authored [second]) scheme.request) = true :=
  ClosedGroundMenu.projected_receipt authored scheme SymbolicAudit.accepted rfl v [second] _
    (SymbolicGroundLink.project_shape authored scheme SymbolicAudit.accepted [second] v)

end Yulang.I143.C688.ClosedGroundAudit

#print axioms Yulang.I143.C688.ClosedGroundMenu.fixed_receipt
#print axioms Yulang.I143.C688.ClosedGroundMenu.projected_receipt
#print axioms Yulang.I143.C688.ClosedGroundMenu.actual_principal
#print axioms Yulang.I143.C688.ClosedGroundMenu.actual_complete
#print axioms Yulang.I143.C688.ClosedGroundAudit.all_ground_valuations
