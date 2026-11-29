import Yulang.GeneralDeclarativeI65I74G07ExactAssessmentTape510
import Yulang.GeneralDeclarativeI65I74StreamingOriginalMixedRoster506

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open RetainedFull445 (FullProblem)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWitnessModeCoverage357 (checkDecl declaration_exact DeclarationCovered)
open GeneralDeclarativeI65 (DeepHead)
open CommonRoleOutermostResolver (All₂)
open CandidateTape485 (OriginalRosterCell485 rosterCell485)
open SourceSupport502 (StreamingOriginalMixedChoice506 streamOriginalMixedRoster506
  streamed_original_roster_is_exact_for_the_same_existing_deep_head506
  the_fixed_mixed_capture_certificate_replays_the_actual_ordered_original_head505)

def packetToAuthoredCandidate510 {p : FullProblem} {i ord : Nat} {d : Declaration}
    (checked : CheckedVisible510 p.old.state.core p.old.root)
    (pck : StreamingOriginalMixedChoice506 p i ord d)
    (covered : DeclarationCovered p.old.state.core.current.environment d) :
    AuthoredCandidate p.old.state.core p.old.root d :=
  let member := List.mem_of_getElem? pck.cell.1
  ⟨member,covered,(checked d member).signature,.ordered pck.witness.capture
    (the_fixed_mixed_capture_certificate_replays_the_actual_ordered_original_head505 pck.witness)⟩

/-- Use the executable ordered-positive search, not a supplied capture or
a declared dictionary. Unsupported coverage and uncovered head are both no result. -/
def findOriginalOrderedCandidate510 (p : FullProblem)
    (checked : CheckedVisible510 p.old.state.core p.old.root)
    (i ord : Nat) (d : Declaration) :
    Option (AuthoredCandidate p.old.state.core p.old.root d) :=
  if covered : checkDecl p.old.state.core.current.environment d = true then
    (streamOriginalMixedRoster506 p i ord d).map fun x =>
      packetToAuthoredCandidate510 checked x ((declaration_exact ..).mp covered)
  else none

theorem positive_candidate_search_is_exact_for_covered_ordered_heads_on_the_original_roster510
    (p : FullProblem) (checked : CheckedVisible510 p.old.state.core p.old.root)
    (i ord : Nat) (d : Declaration) :
    (findOriginalOrderedCandidate510 p checked i ord d).isSome = true ↔
      DeclarationCovered p.old.state.core.current.environment d ∧
      OriginalRosterCell485 p i (ord,d) ∧
      ∃ cap, All₂ (DeepHead p.old.state.core cap) p.old.root.demand.arguments d.head := by
  by_cases cover : checkDecl p.old.state.core.current.environment d = true
  · simp only [findOriginalOrderedCandidate510,dite_eq_left cover,Option.isSome_map,
      streamed_original_roster_is_exact_for_the_same_existing_deep_head506,
      (declaration_exact ..).mp cover,true_and]
  · rw [findOriginalOrderedCandidate510,dite_eq_right cover]
    simp [←declaration_exact,cover]

/-- Alternative statuses come only from a typed independent local reader;
a failed ordered probe is not a definitive miss or a waiting reason. -/
abbrev NonPositiveOriginalReader510 (p : FullProblem) :=
  (i ord : Nat) → (d : Declaration) → OriginalRosterCell485 p i (ord,d) →
    Option (RigidCandidateMiss p.old.state.core p.old.root d ⊕
      PendingCandidate p.old.state.core p.old.root d)

def originalAssessment510 (p : FullProblem)
    (checked : CheckedVisible510 p.old.state.core p.old.root)
    (remaining : NonPositiveOriginalReader510 p) :
    AssessmentReader510 p.old.state.core p.old.root := fun i d => do
  let (ord,_row) ← rosterCell485 p i
  if hit : rosterCell485 p i = some (ord,d) then
    match findOriginalOrderedCandidate510 p checked i ord d with
    | some candidate => pure (.matched candidate)
    | none =>
      (remaining i ord d ((CandidateTape485.roster_cell_reads_exactly_its_two_original_slots485 ..).mp hit)).map
        fun alternative =>
          match alternative with
          | .inl miss => .incompatible miss
          | .inr wait => .waiting wait
  else none

def scanSourceTape510 (p : FullProblem)
    (checked : CheckedVisible510 p.old.state.core p.old.root)
    (remaining : NonPositiveOriginalReader510 p) :
    Option (CandidateTape p.old.state.core p.old.root (visible p.old.state.core p.old.root)) :=
  checkVisibleAssessments510 (originalAssessment510 p checked remaining)

theorem a_read_positive_original_assessment_beats_the_alternative_reader510
    (p : FullProblem) (checked : CheckedVisible510 p.old.state.core p.old.root)
    (remaining : NonPositiveOriginalReader510 p) (i ord : Nat) (d : Declaration)
    (original : OriginalRosterCell485 p i (ord,d)) (c : AuthoredCandidate p.old.state.core p.old.root d)
    (read : findOriginalOrderedCandidate510 p checked i ord d = some c) :
    originalAssessment510 p checked remaining i d = some (.matched c) := by
  have cell := (CandidateTape485.roster_cell_reads_exactly_its_two_original_slots485 ..).mpr original
  simp [originalAssessment510,cell,read]

theorem an_unsupported_ordered_slot_does_not_turn_into_a_status510
    (p : FullProblem) (checked : CheckedVisible510 p.old.state.core p.old.root)
    (remaining : NonPositiveOriginalReader510 p) (i ord : Nat) (d : Declaration)
    (original : OriginalRosterCell485 p i (ord,d))
    (noneFound : findOriginalOrderedCandidate510 p checked i ord d = none)
    (noIndependent : remaining i ord d original = none) :
    originalAssessment510 p checked remaining i d = none := by
  have cell := (CandidateTape485.roster_cell_reads_exactly_its_two_original_slots485 ..).mpr original
  simp [originalAssessment510,cell,noneFound,noIndependent]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
