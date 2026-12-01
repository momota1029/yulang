import Yulang.GeneralDeclarativeI65I74G13AfterElection527
import Yulang.GeneralDeclarativeI65I74G13RetainedBoundary527

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalCenters527

open GeneralDeclarativeWhere319 (Capture)
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open MergedAmbiguity522 (G09OriginalReader522)
open OriginalElection524
open OriginalDefault526
open CandidateTape485

def checkCenterTapeAfterOriginalG10527 {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (gate : Option PreElection485) (claim : List CenterReceipt527) : Bool :=
  ((prepareExactCentersAfterOriginalG10527 read gate).map fun out => decide (claim = out.report)).getD false

theorem the_g13_after_election_checker_is_exact_against_an_independent_original_report527
    {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (gate : Option PreElection485) (claim : List CenterReceipt527) :
    checkCenterTapeAfterOriginalG10527 read gate claim = true ↔
      ∃ out : AfterElectionCenterReport527 read,
        ExactG10Winner524 read gate out.chosen ∧
        ExactCenterTape527 Capture.center out.row.binders p.old.root.demand.arguments claim := by
  constructor
  · intro ok
    cases produced : prepareExactCentersAfterOriginalG10527 read gate with
    | none => simp [checkCenterTapeAfterOriginalG10527,produced] at ok
    | some out =>
      have outExact := (original_winner_is_decided_before_the_report_reads_the_actual_center_rows527 ..).mp produced
      have same : claim = out.report := by
        simpa [checkCenterTapeAfterOriginalG10527,produced] using ok
      exact ⟨out,outExact.1,same.symm ▸ outExact.2⟩
  · rintro ⟨out,won,exactRows⟩
    let correct := {out with report := claim}
    have produced : prepareExactCentersAfterOriginalG10527 read gate = some correct :=
      (original_winner_is_decided_before_the_report_reads_the_actual_center_rows527 read gate correct).mpr ⟨won,exactRows⟩
    simp [checkCenterTapeAfterOriginalG10527,produced,correct]

theorem no_post_choice_receipt_can_bypass_a_real_raw_k2_return527
    {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (gate : Option PreElection485)
    (loops : GeneralDeclarativePriority321.RootRecurs p.old.state.core.current.ordinary p.old.root.demand)
    (claim : List CenterReceipt527) :
    prepareExactCentersAfterOriginalG10527 read gate = none ∧
      checkCenterTapeAfterOriginalG10527 read gate claim = false := by
  have h := explicit_and_default_compilation_does_not_bypass_a_real_raw_root_return526 read gate loops
  simp [checkCenterTapeAfterOriginalG10527,prepareExactCentersAfterOriginalG10527,h]

theorem no_post_choice_receipt_changes_the_original_g10_preflight_failure527
    {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (gate : Option PreElection485)
    (noWinner : electPreflightFirst524 read gate = none) (claim : List CenterReceipt527) :
    checkCenterTapeAfterOriginalG10527 read gate claim = false := by
  simp [checkCenterTapeAfterOriginalG10527,prepareExactCentersAfterOriginalG10527,readSelectedOutputFrame526,noWinner]

end Yulang.GeneralDeclarativeI65.I72.OriginalCenters527
