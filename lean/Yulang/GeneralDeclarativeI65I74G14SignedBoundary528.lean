import Yulang.GeneralDeclarativeI65I74G14AfterElection528
import Yulang.GeneralDeclarativeI65I74G12SignedPriority526

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalProjection528

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open OriginalElection524
open MergedAmbiguity522 (G09OriginalReader522)
open WholeMerge517
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open CandidateTape485

def prepareSignedProjections528 {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (catalogue : ProjectionCatalogue528 read) : Option (ElectedProjectionReport528 read) :=
  prepareElectedProjections528 read (gateOpenRoster519 p gd pos rel coords permit receipt) catalogue

theorem signed_G14_reads_the_original_complete_winner_then_the_exact_original_projection_rows528
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (catalogue : ProjectionCatalogue528 read) (o : ElectedProjectionReport528 read) :
    prepareSignedProjections528 read gd pos rel coords permit receipt catalogue = some o ↔
      ExactG10Winner524 read (gateOpenRoster519 p gd pos rel coords permit receipt) o.seat ∧
      catalogue o.seat o.frame = some o.source ∧ ExactProjectionTape528 o.source o.rows :=
  prepared_projection_report_is_exact_at_the_already_elected_original_frame528
    read (gateOpenRoster519 p gd pos rel coords permit receipt) catalogue o

theorem any_independent_ordinary_signed_return_blocks_all_G14_reports_before_reading_projection_rows528
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (Allowed : Nat → CandidateVisitKey485 n → Prop)
    (lawful : ∀ ord key, permit ord key = true ↔ Allowed ord key)
    (i : Fin (visible485 p).length) (returns : IndependentOpenReturn519 p gd pos rel coords Allowed i.val)
    (catalogue : ProjectionCatalogue528 read) :
    prepareSignedProjections528 read gd pos rel coords permit receipt catalogue = none := by
  cases ran : prepareSignedProjections528 read gd pos rel coords permit receipt catalogue with
  | none => rfl
  | some o =>
    have elected := (signed_G14_reads_the_original_complete_winner_then_the_exact_original_projection_rows528
      read gd pos rel coords permit receipt catalogue o).mp ran |>.1
    have old : signedOriginalSeat524 read gd pos rel coords permit receipt = some o.seat :=
      (original_election_is_exactly_unique_matched_seat_of_complete_independent_list524 ..).mpr elected
    obtain ⟨_,_,_,_,_,noReturn,_,_⟩ :=
      (g10_election_is_exact_against_independent_signed_K2_on_the_same_complete_source524
        read gd pos rel coords permit receipt Allowed lawful o.seat).mp old
    exact (noReturn i returns).elim

end Yulang.GeneralDeclarativeI65.I72.OriginalProjection528
