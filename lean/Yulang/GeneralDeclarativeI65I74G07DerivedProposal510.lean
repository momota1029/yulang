import Yulang.GeneralDeclarativeI65I74G07OriginalVisitCode510

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeWitnessTree349 (dictionaryTree)

structure DerivedOriginalProposal510 (p : FullProblem) where
  visits : TreeCode509
  report : Checker408.Result
  wire : G07Wire508
  rows : List (RetainedEquation p.state.base)

/-- Build the old report and three-field wire from a checked source visit,
then run the unmodified pre-write checker. This operation writes nothing. -/
def deriveOriginalProposal510 {p : FullProblem} (s : SourceLedger502 p)
    (inputs : List (PhysicalPinnedSource510 p)) (depth : Nat)
    (k : G07Key508) (lo hi : EndpointShape508) (u : G07UseKey508)
    (evidence : PreparedSelectedWire509) : Option (DerivedOriginalProposal510 p) := do
  let read := readEventsFromPinnedInputs510 inputs
  let visits ← planVisitTree510 (locateUniquePinnedEvent510 inputs) depth p.old.root
  let ⟨d,t⟩ ← replayOriginalTree509 read p.old.root visits
  let report : Checker408.Result := ⟨dictionaryTree d,.selected d,exactTreeWrites508 t⟩
  let wire := encodeSelectedPackets509 k ⟨visits,evidence⟩
  let rows ← proposeFlatWrites509 s read k lo hi u report wire
  pure ⟨visits,report,wire,rows⟩

theorem produced_proposal_has_the_same_original_tree_and_checked_old_wire510 {p : FullProblem}
    (s : SourceLedger502 p) (inputs : List (PhysicalPinnedSource510 p)) (depth : Nat)
    (k : G07Key508) (lo hi : EndpointShape508) (u : G07UseKey508) (proof : PreparedSelectedWire509)
    (a : DerivedOriginalProposal510 p) (made : deriveOriginalProposal510 s inputs depth k lo hi u proof = some a) :
    OriginalOrderedVisitPlan510 (locateUniquePinnedEvent510 inputs) depth p.old.root a.visits ∧
      (∃ (d : CommonRoleOutermostResolver.Dictionary) (t : OriginalSelectedTree508 p p.old.root d),
      replayOriginalTree509 (readEventsFromPinnedInputs510 inputs) p.old.root a.visits = some ⟨d,t⟩ ∧
      a.report = ⟨dictionaryTree d,.selected d,exactTreeWrites508 t⟩) ∧
      decodeSelectedPackets509 k a.wire = some ⟨a.visits,proof⟩ ∧
      proposeFlatWrites509 s (readEventsFromPinnedInputs510 inputs) k lo hi u a.report a.wire = some a.rows := by
  unfold deriveOriginalProposal510 at made
  obtain ⟨visits,planned,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨⟨d,t⟩,traced,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨rows,checked,conclusion⟩ := Option.bind_eq_some_iff.mp made
  cases Option.some.inj conclusion
  exact ⟨(source_visit_planner_reflects_and_preserves_the_independent_ordered_plan510 ..).mp planned,
    ⟨d,t,traced,rfl⟩,selected_packets_roundtrip_using_only_the_old_three_nat_fields509 ..,checked⟩

theorem a_derived_proposal_has_every_original_meaning_only_in_the_postwrite_snapshot510 {p : FullProblem}
    (s : SourceLedger502 p) (inputs : List (PhysicalPinnedSource510 p)) (depth : Nat)
    (k : G07Key508) (lo hi : EndpointShape508) (u : G07UseKey508) (proof : PreparedSelectedWire509)
    (a : DerivedOriginalProposal510 p) (made : deriveOriginalProposal510 s inputs depth k lo hi u proof = some a) :
    a.rows.map decodeRowWrite509 = a.report.writes ∧
      ∀ m, FitsFull (appendExactRows509 p a.rows).state m →
        ExactResidualEvidence508 (appendExactRows509 p a.rows) (appendSourceLedger509 a.rows s)
          m (.selected k lo hi u a.report) :=
  a_successful_flat_proposal_means_the_same_report_in_every_postwrite_fit509 s
    (readEventsFromPinnedInputs510 inputs) k lo hi u a.report a.wire a.rows
    (produced_proposal_has_the_same_original_tree_and_checked_old_wire510 s inputs depth k lo hi u proof a made).2.2.2

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
