import Yulang.GeneralDeclarativeI65I74G07C415ReplaysOriginal511

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem Result)
open ClosedResidual415 (VerifiedClosed exactReport ClassifiedAs ReportEvidence ClosedWire
  complete_residual_has_exact_selected_report415 closed_R7_trace_model_meaning415)
open Check408 (matchesNoWrites matchesNoWrites_exact408)

def closedSourceReport511 {p : Problem} (v : VerifiedClosed p) : Result :=
  exactReport v.parent.candidate.decl v.child.candidate.decl

def deriveClosedSourceReport511 (p : Problem) : Option Result :=
  (discoverOldClosedSelection511 p).map closedSourceReport511

def checkDiscoveredClosedReport511 (p : Problem) (r : Result) : Bool :=
  match deriveClosedSourceReport511 p with
  | none => false
  | some known => matchesNoWrites r known.tree known.verdict

theorem verification_of_reconstructed_closed_report_is_literal_and_outputless511
    (p : Problem) (r : Result) :
    checkDiscoveredClosedReport511 p r = true ↔ deriveClosedSourceReport511 p = some r := by
  cases received : deriveClosedSourceReport511 p with
  | none => simp [checkDiscoveredClosedReport511,received]
  | some known =>
    have empty : known.writes = [] := by
      obtain ⟨v,_,eq⟩ := Option.map_eq_some_iff.mp received
      subst known
      rfl
    simp only [checkDiscoveredClosedReport511,received,matchesNoWrites_exact408,Option.some.injEq]
    constructor
    · rintro ⟨tree,verdict,writes⟩
      cases known
      cases r
      simp_all
    · intro same
      subst r
      exact ⟨rfl,rfl,empty⟩

theorem source_derived_C415_report_has_its_original_proof_and_same_snapshot_meaning511
    (p : Problem) (r : Result) (made : deriveClosedSourceReport511 p = some r) :
    r.writes = [] ∧ ClassifiedAs p.state p.root r ∧
      ∀ m, Fits p.state m → ReportEvidence p.state m p.root r := by
  obtain ⟨v,_,same⟩ := Option.map_eq_some_iff.mp made
  subst r
  have exact := complete_residual_has_exact_selected_report415 v
  refine ⟨rfl,exact,?_⟩
  intro m fit
  obtain ⟨e,t,summary,written⟩ := exact
  exact ⟨e,t,summary,written,closed_R7_trace_model_meaning415 t m fit⟩

theorem every_previously_accepted_C415_packet_has_the_same_source_derived_report511
    (p : Problem) (r : Result) (w : ClosedWire)
    (accepted : ClosedResidual415.check p r (.closedRows w) = true) :
    deriveClosedSourceReport511 p = some r := by
  obtain ⟨v,read,equal⟩ := ClosedResidual415.checked_closed_rows_reflect_original415 p r w accepted
  simp only [deriveClosedSourceReport511,discovery_reproduces_every_old_verified_C415_source_object511 p w v read,
    Option.map_some,Option.some.injEq]
  exact equal.symm

theorem source_derived_closed_report_cannot_override_existing_raw_cycle511
    (p : Problem) (r : Result) (raw : RootCycle p.state p.root) :
    checkDiscoveredClosedReport511 p r = false := by
  simp [checkDiscoveredClosedReport511,deriveClosedSourceReport511,
    opening_raw_cycle_blocks_the_new_legacy_reader_without_changing_the_old_rule511 p raw]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
