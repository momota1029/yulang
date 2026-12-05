import ReceiptSingleton657

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652

namespace C657Receipt

def withoutCovariance : Receipt := {activeReceipt with edges := activeReceipt.edges.dropLast}
def reverseCovariance : Receipt := {activeReceipt with edges := activeReceipt.edges.map fun e =>
  if e.basis = .covariance then
    {e with low := .head,high := .argument,fromSite := e.intoSite,intoSite := e.fromSite}
  else e}
def wrongKind : Receipt := {activeReceipt with kind := .value}
def wrongPolarity : Receipt := {activeReceipt with polarity := .negative}

/-- Exact physical receipt checking distinguishes a dropped directional
edge, an edge with its original endpoints swapped, and either kind or
variance changes on the actual nonempty-row source. -/
theorem authored_mutated_receipts_rejected657 :
    checkReceipt active call withoutCovariance = false ∧
    checkReceipt active call reverseCovariance = false ∧
    checkReceipt active call wrongKind = false ∧
    checkReceipt active call wrongPolarity = false := by
  have rejected (r : Receipt) (diff : r ≠ activeReceipt) : checkReceipt active call r = false := by
    cases ret : checkReceipt active call r with
    | false => rfl
    | true => exact False.elim (diff ((active_receipt_iff _).mp ret))
  refine ⟨rejected _ ?_,rejected _ ?_,rejected _ ?_,rejected _ ?_⟩
  · intro same
    have bad := congrArg (fun r : Receipt => r.edges.length) same
    change 5 = 6 at bad
    contradiction
  · intro same
    have bad := congrArg (fun r : Receipt => (r.edges[5]?).map (·.low)) same
    change some Slot.head = some Slot.argument at bad
    contradiction
  · intro same
    have bad := congrArg Receipt.kind same
    change Kind.value = Kind.row at bad
    contradiction
  · intro same
    have bad := congrArg Receipt.polarity same
    change Polarity.negative = Polarity.positive at bad
    contradiction

#print axioms authored_mutated_receipts_rejected657
end C657Receipt
