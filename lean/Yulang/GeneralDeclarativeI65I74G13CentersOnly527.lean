import Yulang.GeneralDeclarativeI65I74G13ExactChecker527

namespace Yulang.GeneralDeclarativeI65.I72.OriginalCenters527

theorem replay_of_a_single_receipt_reads_only_the_actual_center_projection527
    {Arg : Type} (center : Arg → Nat) (bs : List Nat) (args : List Arg) (j : Nat) :
    readCenterReceiptAt527 center bs args j =
      readCenterReceiptAt527 id bs (args.map center) j := by
  unfold readCenterReceiptAt527
  cases hj : bs[j]? with
  | none => simp
  | some n =>
    cases hi : firstOriginalIndex527 bs n with
    | none => simp [hi]
    | some i =>
      cases ha : args[i]? <;> cases hb : args[j]? <;>
        simp [hi,ha,hb,List.getElem?_map,id]

theorem swapping_only_endpoints_preserves_every_original_tie_but_does_not_choose_a_winner527
    {Arg Other : Type} (left : Arg → Nat) (right : Other → Nat)
    (bs : List Nat) (args : List Arg) (other : List Other)
    (centers : args.map left = other.map right) :
    produceCenterTape527 left bs args = produceCenterTape527 right bs other := by
  apply congrArg (fun r => (List.range bs.length).filterMap r)
  funext j
  rw [replay_of_a_single_receipt_reads_only_the_actual_center_projection527 left bs args j,
    replay_of_a_single_receipt_reads_only_the_actual_center_projection527 right bs other j,centers]

theorem endpoint_changes_cannot_fabricate_or_erase_a_checkable_center_receipt527
    {Arg Other : Type} (left : Arg → Nat) (right : Other → Nat)
    (bs : List Nat) (args : List Arg) (other : List Other)
    (centers : args.map left = other.map right) (claimed : List CenterReceipt527) :
    checkOrderedCenterTape527 left bs args claimed = checkOrderedCenterTape527 right bs other claimed := by
  unfold checkOrderedCenterTape527
  rw [swapping_only_endpoints_preserves_every_original_tie_but_does_not_choose_a_winner527 left right bs args other centers]

end Yulang.GeneralDeclarativeI65.I72.OriginalCenters527
