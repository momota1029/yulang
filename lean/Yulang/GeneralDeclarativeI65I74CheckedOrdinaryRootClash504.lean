import Yulang.GeneralDeclarativeI65I74OrdinaryRootNoWindow504
import Yulang.GeneralDeclarativeI65I74SourceSupplyClashDispatch503

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open RetainedFull445 (FullProblem)
open CandidateTape485 (OriginalRosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open G06Scope498

/-- A separate, scoped certificate entry. False means no certificate from
this route. No classification or production dispatcher is changed. -/
def checkOrdinaryRootClash504 {p : FullProblem} (s : SourceLedger502 p)
    (key : G06ConflictKey498) (wire : G06FiniteWitness498) : Bool :=
  (!checkG06ActualRawRoot498 p) &&
    (checkOrdinaryRootNoWindow504 p key &&
      (checkIndependentClash503 s key && wire.localData.isEmpty))

theorem guarded_positive_packet_is_exact_for_the_named_scope504
    {p : FullProblem} (s : SourceLedger502 p) (key : G06ConflictKey498) (wire : G06FiniteWitness498) :
    checkOrdinaryRootClash504 s key wire = true ↔
      ¬ RootCycle p.old.state p.old.root ∧
      (∃ d, OriginalRosterCell485 p key.index (key.ordinal,d) ∧ OrdinaryRootNoWindow504 p key d) ∧
      KnownClash502 s key ∧ wire.localData = [] := by
  have root := g06_raw_root_test_does_not_need_a_support_table498 p
  have exactGuard := executable_ordinary_root_guard_is_exact504 p key
  have clash := the_computable_source_clash_test_is_exact_for_every_independent_ledger503 (s := s) (key := key)
  cases b : checkG06ActualRawRoot498 p <;>
    simp [checkOrdinaryRootClash504,b,← root,← exactGuard,← clash,List.isEmpty_iff]

theorem positive_gate_preserves_the_old_diagnostic_but_adds_the_independent_guard504
    {p : FullProblem} (s : SourceLedger502 p) (key : G06ConflictKey498) (wire : G06FiniteWitness498) :
    checkOrdinaryRootClash504 s key wire = true ↔
      checkSourceSupplyClash503 s key wire = true ∧ checkOrdinaryRootNoWindow504 p key = true := by
  rw [guarded_positive_packet_is_exact_for_the_named_scope504,
    compiled_clash_input_keeps_the_original_raw_root_priority_and_exact_local_token503,
    executable_ordinary_root_guard_is_exact504]
  constructor
  · rintro ⟨root,guard,clash,empty⟩
    exact ⟨⟨root,clash,empty⟩,guard⟩
  · rintro ⟨⟨root,clash,empty⟩,guard⟩
    exact ⟨root,guard,clash,empty⟩

theorem positive_gate_supplies_the_original_G06_model_evidence_for_every_old_fit504
    {p : FullProblem} (s : SourceLedger502 p) (key : G06ConflictKey498) (wire : G06FiniteWitness498)
    (positive : checkOrdinaryRootClash504 s key wire = true) (m : I72.Model) (fit : Fits p.old.state m) :
    G06OriginalModelEvidence498 m s.allowed (.positiveMismatch key) := by
  obtain ⟨_,⟨d,roster,root⟩,clash,_⟩ := (guarded_positive_packet_is_exact_for_the_named_scope504 ..).mp positive
  exact ⟨d,roster,fun capture =>
    a_same_site_expected_head_bridge_is_sufficient_for_the_original_old_fit_obligation503 clash
      (checked_no_window_root_has_the_missing_ordinary_tag_in_every_old_fit504 root) m fit capture⟩

theorem old_model_meaning_is_not_required_to_run_the_positive_gate504
    {p : FullProblem} (s : SourceLedger502 p) (key : G06ConflictKey498) (wire : G06FiniteWitness498)
    (accepted : checkOrdinaryRootClash504 s key wire = true) :
    G06LocalMeaning498 s.backed s.allowed (KnownClash502 s) (.positiveMismatch key) := by
  obtain ⟨acyclic,_,clash,_⟩ := (guarded_positive_packet_is_exact_for_the_named_scope504 ..).mp accepted
  exact ⟨acyclic,clash⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
