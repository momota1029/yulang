import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootRoute585
import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootRoutingExpected584

/-! Run the identical source-only entry on full C584 fixtures. The
computed views below retain separate physical item/return slots. -/
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace RootRouting584

open SurfaceA1Goal570.Positive Positive575 Keep575 Third575
open SolvedWhere583

structure ProbeAddress where
  ordinal : Nat
  source : Nat
  byte : Nat
  fromSlot : Nat
  toSlot : Nat
  deriving DecidableEq, Repr

structure RouteView where
  seats : List (Nat × Nat)
  ready : List Nat
  probes : List ProbeAddress
  deriving DecidableEq, Repr

def reachedAddress (b : Probe) : ProbeAddress :=
  ⟨b.receipt.parent.registryOrdinal,b.receipt.parent.source,b.receipt.parent.clauseSpan.startByte,
    b.fromSlot,b.targetSlot⟩

/-- Compare all addresses, ready candidates, and every reached authored
location. The raw production outcome is also checked separately. -/
def observedRoute (t : Tape) : Option RouteView :=
  (routeWrittenSolvedRoot t).map fun r =>
    ⟨r.rows.map rowAddress,r.rows.filterMap ready,(r.rows.filterMap reached).map reachedAddress⟩

end RootRouting584
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
