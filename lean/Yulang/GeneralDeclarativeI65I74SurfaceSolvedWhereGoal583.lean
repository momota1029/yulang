import Yulang.GeneralDeclarativeI65I74SurfaceRecursiveSource583
import Yulang.GeneralDeclarativeI65I74SurfaceRecursiveSolvedView583
import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereComplete580

/-! Frozen next boundary. A lexical child is not an elected visit. This
goal only certifies the exact original where probes of the unary solved
payload. It does not turn the absence of a proof into a rejection. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace SolvedWhere583

open S3.NominalWhere579 (Receipt Original read)
open CommonRoleRegularGraph (successors StructuralCycleAt)
open CommonRoleGraphBisimulation (ObservationallyEqual RegularAt)

structure Probe where
  receipt : Receipt
  fromSlot : Nat
  field : Nat
  targetSlot : Nat
  deriving DecidableEq, Repr

/-- Source nomination, physical endpoints, actual field, return path and
the quotient identity are distinct requirements. No equality of physical
item and return ids is required or concluded. -/
def WrittenProbe (f : File) (q : Nat) (c : Call) (a : ValueComponent) (s : Scheme)
    (b : Probe) : Prop :=
  Original f q c b.receipt ∧
  b.fromSlot = b.receipt.pointSlot ∧ b.fromSlot = a.itemSlot ∧
  b.field = a.nextLabel ∧ b.targetSlot = a.retSlot ∧ b.fromSlot ≠ b.targetSlot ∧
  SolvedView583.graphOf s itemNode = .structural b.field [retNode] ∧
  SolvedView583.graphOf s retNode = .structural b.field [retNode] ∧
  ¬ StructuralCycleAt (SolvedView583.graphOf s) itemNode ∧
  StructuralCycleAt (SolvedView583.graphOf s) retNode ∧
  ObservationallyEqual (SolvedView583.graphOf s) itemNode retNode ∧
  RegularAt (SolvedView583.graphOf s) itemNode

/-- Exact ordered probe inventory for originally read lexical children, including
an empty output on a real call having no written child. The current
payload domain is precisely the same as the C582 frozen source domain. -/
def SurfaceSolvedWhereGoal583 : Prop :=
  ∃ scan : Tape → Option (ValueComponent × List Probe),
    ∀ (f : File) (q : Nat) (c : Call) (t : Tape) (p : TypedPrefix) (r : RecTyping),
      SyntaxScope f → CallAt f q c → Emit574.emit f q = some t →
      WrittenPayload f q c t p r →
      ∃ a s probes, scan t = some (a,probes) ∧
        lowerWrittenRecursiveComponent t = some a ∧
        a.retSlot = r.returnedSlot ∧ a.rhsSlot = r.rhsSlot ∧
        a.itemSlot = p.call.itemSlot ∧ a.nextLabel = r.fieldKey ∧
        RegularSolution a s ∧
        read t = some (probes.map Probe.receipt) ∧
        ∀ b, b ∈ probes ↔ WrittenProbe f q c a s b

end SolvedWhere583
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
