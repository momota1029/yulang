import Yulang.I144ValidateC691

namespace Yulang.I144.C691.Controls
open C690.Fragment (Program)
open C690
open Yulang.I143.C689

def familyInput : SymbolicEntry.Input 1 :=
  ⟨C690.Controls.send.table,C690.ValuationObstruction.applied⟩
def familyCall : Program 1 1 := .family familyInput
def accepted (p : Program 1 1) : Nat := (run p).results.length
def atBool := BaseUnionCode.mask [.bool]
def atInt := BaseUnionCode.mask [.int]

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
#guard C690.Fragment.test familyCall
#guard accepted familyCall == 1
#guard (validate familyInput (fun _ => atBool) (run familyCall)).label == "checked"
#guard (validate familyInput (fun _ => atInt) (run familyCall)).label == "empty here"
#guard !(run familyCall).isRejected
#guard accepted (C690.Controls.ground C690.Controls.echo) == 1
#guard (run (C690.Controls.ground C690.Controls.echoBad)).isRejected
#guard accepted (C690.Controls.ground C690.Controls.one) == 1
#guard accepted C690.Controls.familyPair == 1
#guard accepted C690.Controls.familyUnit == 1
#guard !(run (C690.Controls.ground C690.Controls.unionFixture)).isRejected

#print axioms FixedExactC691
#print axioms FixedPrincipalC691
#print axioms FixedRejectionC691
end Yulang.I144.C691.Controls
