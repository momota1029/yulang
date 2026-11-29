import Yulang.GeneralDeclarativeI65I74G10GuardedReader524
import Yulang.GeneralDeclarativeI65I74G08ActualPendingRoster520

set_option maxHeartbeats 35000000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture

open CandidateTape485
open WholeMerge517 WholeMerge517.Fixture
open MergedAmbiguity522 (G09OriginalReader522)

inductive PendingAttempt524 where
  | observed | skipped | insistOnNegative

def pendingG10Request524 (kind : PendingAttempt524) : SourceRequest524 waitingSourceLedger520 :=
  fun _ _ d _ =>
    if first : pendingInspector520 = d then
      match kind with
      | .observed => some (.inl (.waiting (first ▸ realPendingInspector520)))
      | .skipped => none
      | .insistOnNegative => some (.inr ())
    else if second : organicCapture520 = d then
      some (.inl (.originalMatch (.legacy (second ▸ independentlyMatchingCapture520))))
    else none

def pendingG10Reader524 (kind : PendingAttempt524) : G09OriginalReader522 waitingSourceLedger520 :=
  readRequestedGuarded524 (pendingG10Request524 kind)

def genuinePendingMarks524 : List MarkedSeat524 :=
  [⟨⟨0,0,94⟩,.deferred⟩,⟨⟨1,1,95⟩,.matched⟩]

def pendingG10Run524 (kind : PendingAttempt524) : Option (Option Seat524) := do
  let (coords,receipt) ← pendingRealReceipt520
  pure (signedOriginalSeat524 (pendingG10Reader524 kind) waitingChecked520 mixedOpenPositions519
    openLowerDefinedRel519 coords outerPermission520 receipt)

theorem genuine_defer_stays_on_the_whole_safe_signed_tape_but_blocks_its_only_match524 :
    checkOriginalMarks524 (pendingG10Reader524 .observed) genuinePendingMarks524 = true ∧
    (pendingRealReceipt520.bind fun (coords,receipt) =>
      readOpenSignedRoster519 waitingProblem520 waitingChecked520 mixedOpenPositions519
        openLowerDefinedRel519 coords outerPermission520 receipt) = some [(0,false),(1,false)] ∧
    pendingG10Run524 .observed = some none := by
  decide +kernel

theorem the_same_genuine_wait_cannot_be_skipped_or_request_a_positive_mismatch524 :
    readOriginalMarks524 (pendingG10Reader524 .skipped) 0 (visible485 waitingProblem520) = none ∧
    readOriginalMarks524 (pendingG10Reader524 .insistOnNegative) 0 (visible485 waitingProblem520) = none ∧
    checkOriginalMarks524 (pendingG10Reader524 .observed)
      [⟨⟨0,0,94⟩,.incompatible⟩,⟨⟨1,1,95⟩,.matched⟩] = false ∧
    pendingG10Run524 .skipped = some none ∧ pendingG10Run524 .insistOnNegative = some none := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture
