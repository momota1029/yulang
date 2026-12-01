import Yulang.GeneralDeclarativeI65I74G19TernaryRoster533
import Yulang.GeneralDeclarativeI65I74PreElectionTape485
import Yulang.GeneralDeclarativeInspect321

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000
namespace Yulang.MergedChild533
open GeneralDeclarativeI65.I72.CandidateTape485
open GeneralDeclarativeI65.I72.RetainedFull445 (FullProblem)
open GeneralDeclarativeI65.I72.MergedAmbiguity522
open GeneralDeclarations (Declaration)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarativeInspect321 (Visit variable_has_no_visit)

def isWrittenBare533 : Pattern → Bool
  | .var _ => true
  | _ => false

theorem written_bare_head_test_reads_only_literal_variable_patterns533 (p : Pattern) :
    isWrittenBare533 p = true ↔ ∃ name, p = .var name := by
  cases p <;> simp [isWrittenBare533]

def allWrittenBare533 (d : Declaration) : Prop :=
  ∀ p ∈ d.head, ∃ name, p = .var name

def bareCandidateGate533 : CandidateCheck Unit :=
  fun _ d _ => if d.head.all isWrittenBare533 then some false else none

def BareCandidateSource533 : CandidateLocal Unit :=
  fun _ d _ result => allWrittenBare533 d ∧ result = false

theorem bare_gate_exact_and_unrecognized_heads_are_not_negative_bits533 :
    ∀ ord d k bit, bareCandidateGate533 ord d k = some bit ↔ BareCandidateSource533 ord d k bit := by
  intro ord d k bit
  have seen : d.head.all isWrittenBare533 = true ↔ allWrittenBare533 d := by
    simp [allWrittenBare533,List.all_eq_true,written_bare_head_test_reads_only_literal_variable_patterns533]
  by_cases yes : d.head.all isWrittenBare533 = true
  · simp [bareCandidateGate533,BareCandidateSource533,yes,seen.mp yes,eq_comm]
  · have notAll : ¬ allWrittenBare533 d := fun h => yes (seen.mpr h)
    simp [bareCandidateGate533,BareCandidateSource533,yes,notAll]

theorem bare_head_positions_have_no_structural_visit_in_any_raw_or_signed_view533
    {d : Declaration} (source : allWrittenBare533 d) {p : Pattern} (found : p ∈ d.head)
    (view : GeneralDeclarativeK2Graph321.View) (root dest : Nat) :
    ∃ name, p = .var name ∧ ¬ Visit view root (.variable name) dest := by
  obtain ⟨name,eq⟩ := source p found
  exact ⟨name,eq,variable_has_no_visit⟩

def barePackets533 (p : FullProblem) : List (Nat × Unit) :=
  (List.range (visible485 p).length).filterMap fun i =>
    (rosterCell485 p i).map (fun (o,_) => (o,()))

theorem generic_bare_gate_uses_all_the_existing_original_slots533
    (p : FullProblem) (out : PreElection485) :
    beforeElection485 p bareCandidateGate533 (barePackets533 p) = some out ↔
      ∃ data, ExactTape485 p BareCandidateSource533 (List.range (visible485 p).length)
        (barePackets533 p) data ∧ gate485 data = out :=
  ordered_pre_election_gate_is_exact_on_the_whole_independent_tape485
    p _ _ bare_gate_exact_and_unrecognized_heads_are_not_negative_bits533 _ out

namespace TernaryLiteral

def actualGate (b : Bool) : Option PreElection485 :=
  beforeElection485 (actualClass b).headProblem bareCandidateGate533
    (barePackets533 (actualClass b).headProblem)

theorem literal_ternary_pre_election_is_read_on_the_original_bare_candidate_tape533 :
    actualGate false = some (.allSafe [1]) ∧ actualGate true = some (.allSafe [1,2]) ∧
    (exactClassReport533 (actualClass false) singleRoster .stableFileEnd (actualGate false) true).result =
      .mergedChildConflict ∧
    (exactClassReport533 (actualClass true) twoRoster .stableFileEnd (actualGate true) true).result =
      .ambiguous [41,42] := by
  decide +kernel

end TernaryLiteral
end Yulang.MergedChild533
