import Yulang.GeneralDeclarativeI65I74SourceSupplyComputableClash503
import Yulang.GeneralDeclarativeI65I74G06FixedGoal500

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open RetainedFull445 (FullProblem)
open G06Scope498
open CandidateTape485 (G05ExactLocalProtocol487)
open OpenTail414 (attachment_membership_guard_is_exact496)

def checkSourceSupplyClash503 {p : FullProblem} (s : SourceLedger502 p)
    (key : G06ConflictKey498) (wire : G06FiniteWitness498) : Bool :=
  checkG06ConcreteEnvelope499 p s.table (readSourceFrame502 s)
    (readClashReceipt502 (executableClashCatalogue503 s))
    (.inr (.positiveMismatch key)) (.inr wire)

theorem compiled_clash_input_keeps_the_original_raw_root_priority_and_exact_local_token503
    {p : FullProblem} (s : SourceLedger502 p) (key : G06ConflictKey498) (wire : G06FiniteWitness498) :
    checkSourceSupplyClash503 s key wire = true ↔
      ¬ RootCycle p.old.state p.old.root ∧ KnownClash502 s key ∧ wire.localData = [] := by
  have connected := (attachment_membership_guard_is_exact496 ..).mpr s.tableAttached
  cases root : checkG06ActualRawRoot498 p
  · have safe : ¬ RootCycle p.old.state p.old.root := by
      rw [← g06_raw_root_test_does_not_need_a_support_table498,root]
      simp
    simpa [checkSourceSupplyClash503,checkG06ConcreteEnvelope499,checkG06DispatchEnvelope499,
      checkG06LocalWire498,root,connected,safe] using
        the_executable_catalogue_feeds_the_original_key_decoder_exactly503 s key wire.localData
  · have cycle := (g06_raw_root_test_does_not_need_a_support_table498 p).mp root
    simp [checkSourceSupplyClash503,checkG06ConcreteEnvelope499,checkG06DispatchEnvelope499,
      checkG06LocalWire498,root,cycle]

theorem the_same_computed_conflict_packets_have_old_model_evidence_when_independently_interpreted503
    {p : FullProblem} {s : SourceLedger502 p} (sem : SourceModelSound502 s)
    (key : G06ConflictKey498) (wire : G06FiniteWitness498)
    (accepted : checkSourceSupplyClash503 s key wire = true) (m : I72.Model)
    (fit : Fits p.old.state m) :
    G06OriginalModelEvidence498 m s.allowed (.positiveMismatch key) := by
  have theReceipts := exact_positive_source_receipts_need_no_classical_selection_of_the_clash_keys503 (s := s)
  exact (concrete_g06_local_entry_retains_original_where_meaning_in_each_fit499
    (independent_source_rows_supply_the_exact_G06_support_table502 s)
    (the_original_frame_list_decoder_has_exact_independent_authority502 s)
    (shared_source_clashes_supply_the_legacy_positive_input_with_old_models502 sem theReceipts.1 theReceipts.2)
    (.positiveMismatch key) wire accepted).2 m fit

theorem exact_G05_classifier_plus_independent_ledger_supplies_both_receipt_lists503
    {p : FullProblem} (s : SourceLedger502 p) (select : CandidateReceipt502 → Bool)
    (law : ∀ row ∈ sourceCandidateSuperset503 p, select row = true ↔
      LocalVerdict502 s row.index row.ordinal row.declaration row.verdict) :
    G05ExactLocalProtocol487 (readCandidateReceipt502 (chooseCandidateCatalogue503 (p := p) select))
      (LocalVerdict502 s) ∧
    (∀ key token, readClashReceipt502 (executableClashCatalogue503 s) key token = true →
      KnownClash502 s key) ∧
    (∀ key, KnownClash502 s key → ∃ token, readClashReceipt502 (executableClashCatalogue503 s) key token = true) :=
  ⟨any_exact_independent_classifier_compiles_to_the_existing_G05_receipt_protocol503 s select law,
    exact_positive_source_receipts_need_no_classical_selection_of_the_clash_keys503 s⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
