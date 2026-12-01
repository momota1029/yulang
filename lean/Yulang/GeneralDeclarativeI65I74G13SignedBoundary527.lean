import Yulang.GeneralDeclarativeI65I74G13GuardedCheck527
import Yulang.GeneralDeclarativeI65I74G12SignedPriority526

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalCenters527

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open OriginalElection524
open MergedAmbiguity522 (G09OriginalReader522)
open WholeMerge517
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open CandidateTape485
open GeneralDeclarativeWhere319 (Capture)

def prepareSignedCenters527 {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n) :
    Option (AfterElectionCenterReport527 read) :=
  prepareExactCentersAfterOriginalG10527 read (gateOpenRoster519 p gd pos rel coords permit receipt)

theorem ordinary_signed_g13_uses_the_same_original_roster_and_exact_source_positions527
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat} (read : G09OriginalReader522 s)
    (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (out : AfterElectionCenterReport527 read) :
    prepareSignedCenters527 read gd pos rel coords permit receipt = some out ↔
      ExactG10Winner524 read (gateOpenRoster519 p gd pos rel coords permit receipt) out.chosen ∧
      ExactCenterTape527 Capture.center out.row.binders p.old.root.demand.arguments out.report :=
  original_winner_is_decided_before_the_report_reads_the_actual_center_rows527 read (gateOpenRoster519 p gd pos rel coords permit receipt) out

theorem a_real_independent_ordinary_signed_return_blocks_g13_before_any_new_tie527
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (Allowed : Nat → CandidateVisitKey485 n → Prop)
    (lawful : ∀ ord key, permit ord key = true ↔ Allowed ord key)
    (i : Fin (visible485 p).length) (returns : IndependentOpenReturn519 p gd pos rel coords Allowed i.val) :
    prepareSignedCenters527 read gd pos rel coords permit receipt = none := by
  cases ran : prepareSignedCenters527 read gd pos rel coords permit receipt with
  | none => rfl
  | some out =>
    have elected := (ordinary_signed_g13_uses_the_same_original_roster_and_exact_source_positions527 read gd pos rel coords permit receipt out).mp ran |>.1
    have old : signedOriginalSeat524 read gd pos rel coords permit receipt = some out.chosen :=
      (original_election_is_exactly_unique_matched_seat_of_complete_independent_list524 ..).mpr elected
    obtain ⟨_,_,_,_,_,noReturn,_,_⟩ :=
      (g10_election_is_exact_against_independent_signed_K2_on_the_same_complete_source524
        read gd pos rel coords permit receipt Allowed lawful out.chosen).mp old
    exact (noReturn i returns).elim

end Yulang.GeneralDeclarativeI65.I72.OriginalCenters527
