import Yulang.GeneralDeclarativeI65I74G07C415DiscoveredReport511
import Yulang.GeneralDeclarativeI65I74G07FlatRetainedEntry509
import Yulang.GeneralDeclarativeI65I74FlatSound481

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)

inductive OriginalLaneReport511 where
  | olderFlat (r : Flat481.FlatReport)
  | retainedG07 (r : G07Report508)
  | closedLegacy (r : Checker408.Result)

inductive OriginalLaneWitness511 where
  | olderFlat (w : Flat481.FlatWitness)
  | retainedG07 (w : G07Wire508)
  | closedLegacy

def checkSeparatedOriginalLanes511 {p : FullProblem} (s : SourceLedger502 p)
    (read : ReadActualEvents509 p) : OriginalLaneReport511 → OriginalLaneWitness511 → Bool
  | .olderFlat r,.olderFlat w => Flat481.check_full_flat p r w
  | .retainedG07 r,.retainedG07 w => checkFlatRetained509 s read (.inr r) (.inr w)
  | .closedLegacy r,.closedLegacy => checkDiscoveredClosedReport511 p.old r
  | _,_ => false

def OriginalLaneReport511.tag : OriginalLaneReport511 → Nat
  | .olderFlat _ => 0
  | .retainedG07 _ => 1
  | .closedLegacy _ => 2

def OriginalLaneWitness511.tag : OriginalLaneWitness511 → Nat
  | .olderFlat _ => 0
  | .retainedG07 _ => 1
  | .closedLegacy => 2

theorem no_lane_can_use_a_witness_from_a_different_source_branch511 {p : FullProblem}
    (s : SourceLedger502 p) (read : ReadActualEvents509 p) (r : OriginalLaneReport511)
    (w : OriginalLaneWitness511) (different : r.tag ≠ w.tag) :
    checkSeparatedOriginalLanes511 s read r w = false := by
  cases r <;> cases w <;> first | exact (different rfl).elim | rfl

def ClassifiedInOriginalLane511 {p : FullProblem} (s : SourceLedger502 p) (read : ReadActualEvents509 p) :
    OriginalLaneReport511 → Prop
  | .olderFlat r => Flat481.FlatClassified p r
  | .retainedG07 r => IndependentlyScopedReport509 s read r
  | .closedLegacy r => r.writes = [] ∧ ClosedResidual415.ClassifiedAs p.old.state p.old.root r

def MeaningInOriginalLane511 {p : FullProblem} (s : SourceLedger502 p) (m : I72.Model) :
    OriginalLaneReport511 → Prop
  | .olderFlat r => Flat481.FlatEvidence p m r
  | .retainedG07 r => ExactResidualEvidence508 p s m r
  | .closedLegacy r => ClosedResidual415.ReportEvidence p.old.state m p.old.root r

theorem separated_same_snapshot_checker_has_only_its_own_original_meaning511 {p : FullProblem}
    (s : SourceLedger502 p) (read : ReadActualEvents509 p) (r : OriginalLaneReport511)
    (w : OriginalLaneWitness511) (ok : checkSeparatedOriginalLanes511 s read r w = true) :
    ClassifiedInOriginalLane511 s read r ∧ ∀ m, FitsFull p.state m → MeaningInOriginalLane511 s m r := by
  cases r <;> cases w <;> try contradiction
  case olderFlat.olderFlat report proof =>
    exact Flat481.check_full_flat_sound481 p report proof ok
  case retainedG07.retainedG07 report proof =>
    exact ⟨(exact_three_nat_lists_suffice_for_every_catalogued_retained_report509 s read report).mp ⟨proof,ok⟩,
      fun model fit => accepted_flat_retained_reports_are_sound_in_the_same_state509 s read report proof ok model fit⟩
  case closedLegacy.closedLegacy report =>
    obtain ⟨writes,derived,meaning⟩ := source_derived_C415_report_has_its_original_proof_and_same_snapshot_meaning511
      p.old report ((verification_of_reconstructed_closed_report_is_literal_and_outputless511 ..).mp ok)
    exact ⟨⟨writes,derived⟩,fun m fit => meaning m fit.1⟩

theorem the_unmodified_raw_priority_still_rules_out_all_closed_legacy_packets511 {p : FullProblem}
    (s : SourceLedger502 p) (read : ReadActualEvents509 p) (cycle : RootCycle p.old.state p.old.root) :
    (∀ r w, checkSeparatedOriginalLanes511 s read (.closedLegacy r) w = false) ∧
    (∀ r w, r ≠ .rawRoot → checkSeparatedOriginalLanes511 s read (.retainedG07 r) w = false) := by
  constructor
  · intro r w
    cases w <;> try rfl
    exact source_derived_closed_report_cannot_override_existing_raw_cycle511 p.old r cycle
  · intro r w notRaw
    cases w <;> try rfl
    exact (three_nat_envelope_still_preserves_legacy_and_raw_priority509 s read).2.2 r _ cycle notRaw

theorem separately_tagged_C415_can_replay_every_previously_checked_outputless_packet511 {p : FullProblem}
    (s : SourceLedger502 p) (read : ReadActualEvents509 p) (r : Checker408.Result)
    (w : ClosedResidual415.ClosedWire) (was : ClosedResidual415.check p.old r (.closedRows w) = true) :
    checkSeparatedOriginalLanes511 s read (.closedLegacy r) .closedLegacy = true :=
  (verification_of_reconstructed_closed_report_is_literal_and_outputless511 p.old r).mpr
    (every_previously_accepted_C415_packet_has_the_same_source_derived_report511 p.old r w was)

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
