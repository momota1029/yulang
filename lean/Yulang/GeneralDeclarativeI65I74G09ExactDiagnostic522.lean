import Yulang.GeneralDeclarativeI65I74G09StableGoal522

set_option maxHeartbeats 32000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CandidateTape485 (visible485 PreElection485)
open OpenTail414 (checkRawDemandCycle496 check_raw_demand_cycle_exact496)

def g09AllSafeOnExactOrdinalTape522 (ordinals : List Nat) : Option PreElection485 → Bool
  | some (.allSafe actual) => decide (actual = ordinals)
  | _ => false

theorem the_entire_ordinal_tape_is_exact_in_the_only_admissible_safety_lane522
    (ordinals : List Nat) (gate : Option PreElection485) :
    g09AllSafeOnExactOrdinalTape522 ordinals gate = true ↔ gate = some (.allSafe ordinals) := by
  cases gate with
  | none => simp [g09AllSafeOnExactOrdinalTape522]
  | some what => cases what <;> simp [g09AllSafeOnExactOrdinalTape522]

/-- There is no output reader or materializer in this path. A malformed
or premature ambiguity report is false, not a new `selected` or a new
rejection verdict. -/
def checkStableG09Ambiguity522 {p : FullProblem} {s : SourceLedger502 p}
    (t : G09Roster522 s 0 (visible485 p)) (epoch : G09Epoch522)
    (gate : Option PreElection485) (claimed : List Nat) (report : Checker408.Result) : Bool :=
  decide (epoch = .stableFileEnd) &&
    !checkRawDemandCycle496 p.old.state.core.current.ordinary p.old.root.demand &&
    g09AllSafeOnExactOrdinalTape522 t.rawOrdinals gate &&
    !t.waiting && decide (2 ≤ t.canonicalIds.length) &&
    decide (claimed = t.canonicalIds) && Check408.matchesNoWrites report .ambiguous .ambiguous

theorem stable_ambiguity_acceptance_is_exact_for_the_frozen_local_G09_judgment522
    {p : FullProblem} {s : SourceLedger502 p}
    (t : G09Roster522 s 0 (visible485 p)) (epoch : G09Epoch522)
    (gate : Option PreElection485) (claimed : List Nat) (r : Checker408.Result) :
    checkStableG09Ambiguity522 t epoch gate claimed r = true ↔ ExactG09Ambiguity522 t epoch gate claimed r := by
  simp only [checkStableG09Ambiguity522,ExactG09Ambiguity522,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',the_entire_ordinal_tape_is_exact_in_the_only_admissible_safety_lane522,
    Check408.matchesNoWrites_exact408,← check_raw_demand_cycle_exact496,Bool.not_eq_true]
  simp only [and_assoc]

theorem stable_ambiguity_blocks_a_provisional_an_unread_required_return_or_pending_cell522
    {p : FullProblem} {s : SourceLedger502 p}
    (t : G09Roster522 s 0 (visible485 p)) (epoch : G09Epoch522)
    (gate : Option PreElection485) (claimed : List Nat) (r : Checker408.Result)
    (blocked : epoch = .provisional ∨ gate ≠ some (.allSafe t.rawOrdinals) ∨ t.waiting = true) :
    checkStableG09Ambiguity522 t epoch gate claimed r = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨hEpoch,_,hGate,hWait,_⟩ :=
    (stable_ambiguity_acceptance_is_exact_for_the_frozen_local_G09_judgment522 t epoch gate claimed r).mp accepted
  rcases blocked with h|h|h
  · rw [h] at hEpoch; cases hEpoch
  · exact h hGate
  · rw [h] at hWait; cases hWait

theorem a_stable_G09_report_cannot_contain_an_output_or_update_even_after_two_actual_matches522
    {p : FullProblem} {s : SourceLedger502 p}
    (t : G09Roster522 s 0 (visible485 p)) (epoch : G09Epoch522)
    (gate : Option PreElection485) (claimed : List Nat) (r : Checker408.Result)
    (result : checkStableG09Ambiguity522 t epoch gate claimed r = true) :
      r.tree = .ambiguous ∧ r.verdict = .ambiguous ∧ r.writes = [] :=
  ((stable_ambiguity_acceptance_is_exact_for_the_frozen_local_G09_judgment522 ..).mp result).2.2.2.2.2.2

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
