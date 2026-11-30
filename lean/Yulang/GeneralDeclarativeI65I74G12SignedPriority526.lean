import Yulang.GeneralDeclarativeI65I74G12WherePostfit526

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalDefault526

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open OriginalElection524
open MergedAmbiguity522 (G09OriginalReader522)
open WholeMerge517
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open CandidateTape485
open ResidualScope508 (PhysicalOriginalFrame509)

/-- The old ordinary signed guard is reused without deriving signs
from RHS success. A declared-only input is not silently made ordinary. -/
def emitSignedAuthoredWhere526 {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (frames : List (PhysicalOriginalFrame509 p)) : Option Checker408.Result :=
  if OpenTail414.checkRawDemandCycle496 p.old.state.core.current.ordinary p.old.root.demand then none
  else emitOriginalAuthoredWhere526 read (gateOpenRoster519 p gd pos rel coords permit receipt) frames

theorem the_old_signed_guard_has_the_same_exact_original_mixed_output_report526
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (frames : List (PhysicalOriginalFrame509 p)) (r : Checker408.Result) :
    emitSignedAuthoredWhere526 read gd pos rel coords permit receipt frames = some r ↔
      ExactOriginalAuthoredWhere526 read (gateOpenRoster519 p gd pos rel coords permit receipt) frames r := by
  unfold emitSignedAuthoredWhere526
  split
  · rename_i acceptsRaw
    have loops := (OpenTail414.check_raw_demand_cycle_exact496 ..).mp acceptsRaw
    constructor
    · intro impossible; cases impossible
    · rintro ⟨_,_,_,_,_,_,_,⟨_,_,noLoop,_,_,_⟩,_,_,_⟩
      exact (noLoop loops).elim
  · exact the_complete_default_and_explicit_report_and_where_forest_reflect_the_original_typed_sources526 ..

theorem an_independently_witnessed_signed_return_blocks_default_emission_before_any_rhs526
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (frames : List (PhysicalOriginalFrame509 p)) (Allowed : Nat → CandidateVisitKey485 n → Prop)
    (lawful : ∀ ord key, permit ord key = true ↔ Allowed ord key)
    (i : Fin (visible485 p).length) (returns : IndependentOpenReturn519 p gd pos rel coords Allowed i.val) :
    emitSignedAuthoredWhere526 read gd pos rel coords permit receipt frames = none := by
  cases ran : emitSignedAuthoredWhere526 read gd pos rel coords permit receipt frames with
  | none => rfl
  | some report =>
    obtain ⟨_,_,_,chosen,_,_,_,winner,_,_,_⟩ :=
      (the_old_signed_guard_has_the_same_exact_original_mixed_output_report526 ..).mp ran
    have selected : signedOriginalSeat524 read gd pos rel coords permit receipt = some chosen :=
      (original_election_is_exactly_unique_matched_seat_of_complete_independent_list524 ..).mpr winner
    obtain ⟨_,_,_,_,_,noReturn,_,_⟩ :=
      (g10_election_is_exact_against_independent_signed_K2_on_the_same_complete_source524
        read gd pos rel coords permit receipt Allowed lawful chosen).mp selected
    exact (noReturn i returns).elim

end Yulang.GeneralDeclarativeI65.I72.OriginalDefault526
