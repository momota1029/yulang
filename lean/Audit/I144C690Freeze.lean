import Yulang.I144ControlsC690

/-! Fixed source scope and actual entry controls, before proofs of the
new whole-fragment contracts. Guards here are executable observations. -/
namespace Yulang.I144.C690.FreezeAudit
open Yulang.I144.C690.Controls
open Yulang.I144.C690

def sendTemplate : Bool :=
  match (EntryPoint.run family).results with
  | [a] => match a.form with
    | .family template => template.parameter == 0 && template.result == template.parameter &&
        template.latent.target.declaration == 71 && template.latent.target.center == template.parameter &&
        template.latent.weight == [0] && template.immediate.isEmpty
    | .packed => false
  | _ => false

set_option maxRecDepth 15000
set_option maxHeartbeats 8000000
#guard observation (ground echo) == (true,"returned",1)
#guard observation (ground echoBad) == (true,"rejected",0)
#guard observation family == (true,"returned",1)
#guard sendTemplate
#guard observation familyPair == (true,"deferred",0)
#guard observation familyUnit == (true,"deferred",0)
#guard observation (ground one) == (true,"returned",1)
#guard observation (ground strip) == (true,"returned",1)
#guard observation (ground strip2) == (true,"returned",1)
#guard observation (ground field) == (true,"returned",1)
#guard observation (ground branchPair) == (true,"returned",1)
#guard Fragment.test (ground both)
#guard observation (ground unionFixture) == (false,"deferred",0)
#guard observation (ground ordinaryFixture) == (true,"returned",1)

#print axioms Fragment.decidableF
#print axioms GroundClosure.finish
#print axioms GroundClosure.empty
#print axioms EntryPoint.FixedExactC690
#print axioms EntryPoint.FixedPrincipalC690
#print axioms EntryPoint.FixedRejectC690
end Yulang.I144.C690.FreezeAudit
