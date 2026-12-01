import Yulang.GeneralDeclarativeI65I74G08ReadyPairedSelection520
import Yulang.GeneralDeclarativeI65I74WithheldOriginalClash507
import Yulang.GeneralDeclarativeI65I74SourceSupplyNativeCenterCounterexample503

set_option maxHeartbeats 47000000
set_option maxRecDepth 49000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open RetainedFull445 (FullProblem)
open SourceSupport502
open CandidateTape485

theorem when_the_same_original_native_head_can_match_the_paired_election_never_issues_its_withheld_clash520
    {p : FullProblem} (s : SourceLedger502 p) {i ord d}
    (cell : OriginalRosterCell485 p i (ord,d)) (key : G06Scope498.G06ConflictKey498) (token : List Nat)
    (withheld : WithheldOriginalClash507 s key) :
    readReadyPairedNegative520 s cell key token = none := by
  cases received : readReadyPairedNegative520 s cell key token with
  | none => rfl
  | some n =>
    have same := (a_checked_ready_paired_negative_retains_its_exact_source_key_and_empty_original_token520
      cell received).1
    exact False.elim (no_old_clash_is_both_issued_and_withheld507 s key (same ▸ n.guarded) withheld)

namespace Fixture
open SourceSupport502.NativeCenter503
open GeneralDeclarativeI65 (AuthoredCandidate)
open GeneralDeclarativeWitnessSignature349 (checked_signature)
open GeneralDeclarativeWitnessModeCoverage357 (declaration_exact)

theorem exact_native_old_slot_remains_visible520 :
    OriginalRosterCell485 realProblem503 0 (0,original503) :=
  (roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by decide +kernel)

def oldGenuineNativePositive520 : AuthoredCandidate realProblem503.old.state.core realProblem503.old.root original503 :=
  ⟨by decide +kernel,(declaration_exact ..).mp (by decide +kernel),
    checked_signature (by decide +kernel),.ordered (fun _ => point503)
      the_same_original_candidate_has_a_real_declared_native_head503⟩

def askNativeVetoCase520 (attempt : Bool) : ExplicitOriginalRivalRequests520 realProblem503 [] :=
  fun _ _ d _ =>
    if attempt then some (.inr ())
    else if exact : original503 = d then some (.inl (.matched (.legacy (exact ▸ oldGenuineNativePositive520))))
    else none

theorem even_all_lowers_ready_and_a_true_ordinary_clash_do_not_erase_the_real_old_native_match520 :
    allOriginalLowersReady520 ledger503 = true ∧
    checkIndependentClash503 ledger503 clashKey503 = true ∧ checkWithheldOriginalClash507 ledger503 clashKey503 = true ∧
    (readReadyPairedNegative520 ledger503 exact_native_old_slot_remains_visible520 clashKey503 []).isSome = false ∧
    (produceReadyPairedNegative520 ledger503 exact_native_old_slot_remains_visible520).isSome = false ∧
    (readReadyPairedRoster520 ledger503 (askNativeVetoCase520 true) 0 (visible485 realProblem503)).isSome = false := by
  decide +kernel

theorem an_actual_native_match_is_still_a_positive_cell_at_the_same_original_two_slots520 :
    (readReadyPairedRoster520 ledger503 (askNativeVetoCase520 false) 0 (visible485 realProblem503)).map
      (fun t => (t.summary.raw,t.summary.waiting,
        t.summary.positives.map (fun x => (x.visible,x.raw,x.decl.id)))) = some ([0],false,[(0,0,81)]) := by
  decide +kernel

end Fixture
end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
