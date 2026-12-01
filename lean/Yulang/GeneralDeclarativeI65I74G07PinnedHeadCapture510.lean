import Yulang.GeneralDeclarativeI65I74G07PhysicalCaptureTable510
import Yulang.GeneralDeclarativeI65I74OriginalFixedHead507

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open RetainedFull445 (FullProblem)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWitnessModeCoverage357 (checkDecl declaration_exact DeclarationCovered)
open CommonRoleOutermostResolver (All₂)
open CandidateTape485 (OriginalRosterCell485 rosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open SourceSupport502 (findHeadsAtFixedCapture507 fixed_capture_heads_exactly_original_deep_heads507
  fixed_capture_head_list_replays_in_original_order507)
open G06Scope498 (exact_g06_mixed_head_list_replays_original_argument_and_pattern_order499)

abbrev PinnedCandidate510 {p : FullProblem} {i ord : Nat} {d : Declaration}
    (b : PinnedOriginalInputs510 p.old.root i ord d) :=
  {c : AuthoredCandidate p.old.state.core p.old.root d //
    orderedCapture510 c.head = some (captureFromBindingRow510 b.row)}

def checkCandidateAtPinnedCapture510 (p : FullProblem)
    (checked : CheckedVisible510 p.old.state.core p.old.root) {i ord : Nat} {d : Declaration}
    (b : PinnedOriginalInputs510 p.old.root i ord d) : Option (PinnedCandidate510 (p:=p) b) :=
  if atSource : rosterCell485 p i = some (ord,d) then
    if covered : checkDecl p.old.state.core.current.environment d = true then
      let cap := captureFromBindingRow510 b.row
      let s := p.old.state.core
      let as := p.old.root.demand.arguments
      let member := List.mem_of_getElem? ((roster_cell_reads_exactly_its_two_original_slots485 ..).mp atSource).1
      match read : findHeadsAtFixedCapture507 s cap as d.head with
      | none => none
      | some ws =>
        let ok := (exact_g06_mixed_head_list_replays_original_argument_and_pattern_order499 ..).mp
          ⟨ws,fixed_capture_head_list_replays_in_original_order507 s cap as d.head read⟩
        some ⟨⟨member,(declaration_exact ..).mp covered,(checked d member).signature,.ordered cap ok⟩,rfl⟩
    else none
  else none

theorem pinned_head_result_is_exact_for_original_source_triple_function510
    (p : FullProblem) (checked : CheckedVisible510 p.old.state.core p.old.root) {i ord : Nat} {d : Declaration}
    (b : PinnedOriginalInputs510 p.old.root i ord d) :
    (checkCandidateAtPinnedCapture510 p checked b).isSome = true ↔
    OriginalRosterCell485 p i (ord,d) ∧ DeclarationCovered p.old.state.core.current.environment d ∧
      All₂ (DeepHead p.old.state.core (captureFromBindingRow510 b.row)) p.old.root.demand.arguments d.head := by
  by_cases roster : rosterCell485 p i = some (ord,d)
  · have actual := (roster_cell_reads_exactly_its_two_original_slots485 ..).mp roster
    by_cases cover : checkDecl p.old.state.core.current.environment d = true
    · have covers := (declaration_exact ..).mp cover
      rw [checkCandidateAtPinnedCapture510,dite_eq_left roster,dite_eq_left cover]
      simp only [actual,covers,true_and]
      have exactTest := fixed_capture_heads_exactly_original_deep_heads507 p.old.state.core
        (captureFromBindingRow510 b.row) p.old.root.demand.arguments d.head
      split
      next no => simpa [no] using exactTest
      next _ yes => simpa [yes] using exactTest
    · rw [checkCandidateAtPinnedCapture510,dite_eq_left roster,dite_eq_right cover]
      simp [←declaration_exact,cover]
  · rw [checkCandidateAtPinnedCapture510,dite_eq_right roster]
    exact ⟨fun impossible => by contradiction,
      fun h => False.elim (roster ((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr h.1))⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
