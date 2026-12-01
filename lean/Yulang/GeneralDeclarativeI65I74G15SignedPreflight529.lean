import Yulang.GeneralDeclarativeI65I74G15AfterElection529
import Yulang.GeneralDeclarativeI65I74G12SignedPriority526

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalWhere529

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open OriginalElection524
open MergedAmbiguity522 (G09OriginalReader522)
open WholeMerge517
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open CandidateTape485

def prepareSignedWhere529 {R : SourcePrimitives} {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (catalogue : WhereCatalogue529 R read) : Option (ElectedWhereReport529 R read) :=
  prepareOriginalWhere529 read (gateOpenRoster519 p gd pos rel coords permit receipt) catalogue

theorem signed_G15_uses_original_G10_selection_then_source_at_that_exact_physical_seat529
    {R : SourcePrimitives} {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (cat : WhereCatalogue529 R read) (o : ElectedWhereReport529 R read) :
    prepareSignedWhere529 read gd pos rel coords permit receipt cat = some o ↔
      ExactG10Winner524 read (gateOpenRoster519 p gd pos rel coords permit receipt) o.seat ∧
      cat o.seat o.frame = some o.source ∧ o.report = o.source.report :=
  actual_G15_report_read_reflects_the_same_G10_seat_and_actual_where_catalogue529
    read (gateOpenRoster519 p gd pos rel coords permit receipt) cat o

theorem actual_independent_signed_open_return_blocks_G15_before_reading_even_complete_support529
    {R : SourcePrimitives} {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (Allowed : Nat → CandidateVisitKey485 n → Prop)
    (lawful : ∀ ord key, permit ord key = true ↔ Allowed ord key)
    (i : Fin (visible485 p).length) (returns : IndependentOpenReturn519 p gd pos rel coords Allowed i.val)
    (cat : WhereCatalogue529 R read) :
    prepareSignedWhere529 read gd pos rel coords permit receipt cat = none := by
  cases ran : prepareSignedWhere529 read gd pos rel coords permit receipt cat with
  | none => rfl
  | some o =>
    have elected := (signed_G15_uses_original_G10_selection_then_source_at_that_exact_physical_seat529
      read gd pos rel coords permit receipt cat o).mp ran |>.1
    have old : signedOriginalSeat524 read gd pos rel coords permit receipt = some o.seat :=
      (original_election_is_exactly_unique_matched_seat_of_complete_independent_list524 ..).mpr elected
    obtain ⟨_,_,_,_,_,noReturn,_,_⟩ :=
      (g10_election_is_exact_against_independent_signed_K2_on_the_same_complete_source524
        read gd pos rel coords permit receipt Allowed lawful o.seat).mp old
    exact (noReturn i returns).elim

end Yulang.GeneralDeclarativeI65.I72.OriginalWhere529
