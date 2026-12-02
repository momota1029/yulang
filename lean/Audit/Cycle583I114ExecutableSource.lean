import Yulang.GeneralDeclarativeI65I74SurfaceRecursiveInference583
import Yulang.GeneralDeclarativeI65I74SurfaceRecursiveSolvedView583
import Yulang.GeneralDeclarativeI65I74SurfaceRecursiveRenamed583

/-! Diagnostic evaluator only. The recurrence tuple here applies the
existing standalone graph flag. It is not a role resolution return. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
open SurfaceA1Goal570.Positive Keep575 Third575 S3.NominalWhere579
open CommonRoleGraphBisimulation (regularAt)
open CommonRoleRegularGraph (recursiveAt)

def evaluateFixture (f : File) (q : Nat) : Option (Nat × Option (Nat × Nat × Nat × Nat × Bool × Bool)) := do
  let t ← Emit574.emit f q
  let receipts ← read t
  let solved := (inferWrittenRecursiveScheme t).map fun (a,s) =>
    (a.retSlot,a.rhsSlot,a.itemSlot,a.nextLabel,recursiveAt (SolvedView583.graphOf s) itemNode,
      regularAt (SolvedView583.graphOf s) itemNode)
  pure (receipts.length,solved)

#eval evaluateFixture seedFile 10
#eval evaluateFixture thirdFile 10
#eval evaluateFixture captureFile 10
#eval evaluateFixture tailFile 10

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
