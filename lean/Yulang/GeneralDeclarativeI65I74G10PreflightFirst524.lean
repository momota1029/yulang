import Yulang.GeneralDeclarativeI65I74G10SignedElection524
import Yulang.GeneralDeclarativeI65I74G08ActualPairedReturnPriority520

namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CandidateTape485
open MergedAmbiguity522 (G09OriginalReader522)
open WholeMerge517 WholeMerge517.Fixture
open OpenTail414 (checkRawDemandCycle496 check_raw_demand_cycle_exact496)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)

def electPreflightFirst524 {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s)
    (gate : Option PreElection485) : Option Seat524 :=
  if checkRawDemandCycle496 p.old.state.core.current.ordinary p.old.root.demand then none
  else match gate with
  | some (.allSafe _) => electOriginalSeat524 read gate
  | _ => none

theorem raw_and_signed_preflight_can_short_circuit_before_any_g10_assessment_without_changing_election524
    {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s) (gate : Option PreElection485) :
    electPreflightFirst524 read gate = electOriginalSeat524 read gate := by
  have block (why : ∀ picked, ¬ExactG10Winner524 read gate picked) :
      electOriginalSeat524 read gate = none := by
    cases elected : electOriginalSeat524 read gate with
    | none => rfl
    | some picked =>
      exact False.elim (why picked
        ((original_election_is_exactly_unique_matched_seat_of_complete_independent_list524 ..).mp elected))
  cases raw : checkRawDemandCycle496 p.old.state.core.current.ordinary p.old.root.demand with
  | true =>
    have loop := (check_raw_demand_cycle_exact496 ..).mp raw
    simp only [electPreflightFirst524,raw,ite_true]
    exact (block (fun _ ⟨_,_,noLoop,_,_,_⟩ => noLoop loop)).symm
  | false =>
    cases gate with
    | none =>
      simp only [electPreflightFirst524,raw,Bool.false_eq_true,ite_false]
      exact (block (fun _ ⟨_,_,_,bad,_,_⟩ => by cases bad)).symm
    | some gate =>
      cases gate with
      | recursive ord =>
        simp only [electPreflightFirst524,raw,Bool.false_eq_true,ite_false]
        exact (block (fun _ ⟨_,_,_,bad,_,_⟩ => by cases bad)).symm
      | allSafe ord => simp [electPreflightFirst524,raw]

def signedG10PreflightFirst524 {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n) : Option Seat524 :=
  if checkRawDemandCycle496 p.old.state.core.current.ordinary p.old.root.demand then none
  else electPreflightFirst524 read (gateOpenRoster519 p gd pos rel coords permit receipt)

theorem actual_raw_preflight_first_does_not_even_need_to_construct_a_signed_g10_gate_on_raw_k2_524
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (recurs : GeneralDeclarativePriority321.RootRecurs p.old.state.core.current.ordinary p.old.root.demand) :
    signedG10PreflightFirst524 read gd pos rel coords permit receipt = none := by
  simp [signedG10PreflightFirst524,(check_raw_demand_cycle_exact496 ..).mpr recurs]

theorem signed_preflight_first_has_exactly_the_same_g10_head_decision524
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n) :
    signedG10PreflightFirst524 read gd pos rel coords permit receipt =
      signedOriginalSeat524 read gd pos rel coords permit receipt := by
  have known := raw_and_signed_preflight_can_short_circuit_before_any_g10_assessment_without_changing_election524
    read (gateOpenRoster519 p gd pos rel coords permit receipt)
  unfold signedG10PreflightFirst524 signedOriginalSeat524
  cases h : checkRawDemandCycle496 p.old.state.core.current.ordinary p.old.root.demand with
  | false => simpa only [Bool.false_eq_true,ite_false] using known
  | true =>
    simpa only [electPreflightFirst524,h,ite_true] using known

theorem a_real_signed_nested_return_blocks_any_g10_source_read_even_with_a_real_center_clash524
    (read : G09OriginalReader522 nestedReturningLedger520) :
    (nestedReturningSignedReceipt520.bind fun (coords,receipt) =>
      gateOpenRoster519 nestedReturningProblem520 nestedReturningChecked520 nestedReturningGeometry520
        openLowerDefinedRel519 coords pairedInnerWirePermit520 receipt) = some (.recursive [2]) ∧
    (nestedReturningSignedReceipt520.map fun (coords,receipt) =>
      signedG10PreflightFirst524 read nestedReturningChecked520 nestedReturningGeometry520
        openLowerDefinedRel519 coords pairedInnerWirePermit520 receipt) = some none := by
  have got := a_true_authorized_candidate_return_is_not_erased_by_a_real_typed_paired_clash520.2.2.2
  refine ⟨got,?_⟩
  obtain ⟨⟨coords,receipt⟩,source,actual⟩ := Option.bind_eq_some_iff.mp got
  simp [source,signedG10PreflightFirst524,electPreflightFirst524,actual]

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524
