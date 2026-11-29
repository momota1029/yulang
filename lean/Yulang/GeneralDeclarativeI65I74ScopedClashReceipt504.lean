import Yulang.GeneralDeclarativeI65I74OrdinaryRootModelHead504

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open RetainedFull445 (FullProblem)
open CandidateTape485 (OriginalRosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open G06Scope498

/-- This is the explicit narrower relation only. KnownClash502 and
SourceSupply remain unchanged. -/
def GuardedOrdinaryClash504 {p : FullProblem} (s : SourceLedger502 p)
    (key : G06ConflictKey498) : Prop :=
  KnownClash502 s key ∧
  ∃ d, OriginalRosterCell485 p key.index (key.ordinal,d) ∧ OrdinaryRootNoWindow504 p key d

def readGuardedOrdinaryClash504 {p : FullProblem} (s : SourceLedger502 p) : G06ReadConflict498 :=
  fun key token => checkOrdinaryRootNoWindow504 p key &&
    readClashReceipt502 (executableClashCatalogue503 s) key token

theorem refined_conflict_decoder_keeps_the_origin_judgment_and_one_empty_token504
    {p : FullProblem} (s : SourceLedger502 p) (key : G06ConflictKey498) (token : List Nat) :
    readGuardedOrdinaryClash504 s key token = true ↔ GuardedOrdinaryClash504 s key ∧ token = [] := by
  rw [readGuardedOrdinaryClash504,Bool.and_eq_true,executable_ordinary_root_guard_is_exact504,
    the_executable_catalogue_feeds_the_original_key_decoder_exactly503,GuardedOrdinaryClash504]
  constructor
  · rintro ⟨scope,clash,empty⟩
    exact ⟨⟨clash,scope⟩,empty⟩
  · rintro ⟨⟨clash,scope⟩,empty⟩
    exact ⟨scope,clash,empty⟩

theorem repaired_decoder_supplies_exact_original_G06_conflict_input_on_its_named_scope504
    {p : FullProblem} (s : SourceLedger502 p) :
    G06ConflictInputExact498 s.backed (readGuardedOrdinaryClash504 s) (GuardedOrdinaryClash504 s) := by
  constructor
  · intro key
    constructor
    · intro yes
      exact ⟨[],(refined_conflict_decoder_keeps_the_origin_judgment_and_one_empty_token504 ..).mpr ⟨yes,rfl⟩⟩
    · rintro ⟨token,yes⟩
      exact ((refined_conflict_decoder_keeps_the_origin_judgment_and_one_empty_token504 ..).mp yes).1
  · intro key claim
    obtain ⟨clash,witness,reported,root⟩ := claim
    have keep := clash
    obtain ⟨d,pat,arg,_,_,_,roster,pAt,aAt,names,_,_,_,_,backed,link,typed,distinct⟩ := clash
    have eq : witness = d := congrArg Prod.snd
      (Option.some.inj (((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr reported).symm.trans
        ((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr roster)))
    subst witness
    exact ⟨d,pat,arg,roster,pAt,aAt,names,backed,link,typed,distinct,fun m fit capture =>
      a_same_site_expected_head_bridge_is_sufficient_for_the_original_old_fit_obligation503 keep
        (checked_no_window_root_has_the_missing_ordinary_tag_in_every_old_fit504 root) m fit capture⟩

/-- An allowed positive case through the actual previous envelope, not a
replacement for the production entry. Its raw, delayed, and ready lanes use
the old check, with their old authority and source meanings. -/
def scopedG06Envelope504 {p : FullProblem} (s : SourceLedger502 p) :=
  checkG06ConcreteEnvelope499 p s.table (readSourceFrame502 s) (readGuardedOrdinaryClash504 s)

theorem old_envelope_keeps_actual_model_evidence_for_every_accept_on_the_scoped_input504
    {p : FullProblem} (s : SourceLedger502 p) (r : G06Report498) (w : G06FiniteWitness498)
    (accepted : scopedG06Envelope504 s (.inr r) (.inr w) = true)
    (m : I72.Model) (fit : Fits p.old.state m) :
    G06OriginalModelEvidence498 m s.allowed r := by
  exact (concrete_g06_local_entry_retains_original_where_meaning_in_each_fit499
    (independent_source_rows_supply_the_exact_G06_support_table502 s)
    (the_original_frame_list_decoder_has_exact_independent_authority502 s)
    (repaired_decoder_supplies_exact_original_G06_conflict_input_on_its_named_scope504 s)
    r w accepted).2 m fit

theorem direct_guard_and_scoped_old_envelope_agree_for_positive_packets504
    {p : FullProblem} (s : SourceLedger502 p) (key : G06ConflictKey498) (w : G06FiniteWitness498) :
    scopedG06Envelope504 s (.inr (.positiveMismatch key)) (.inr w) =
      checkOrdinaryRootClash504 s key w := by
  have attached := (OpenTail414.attachment_membership_guard_is_exact496 ..).mpr s.tableAttached
  have direct := the_computable_source_clash_test_is_exact_for_every_independent_ledger503 s key
  have good := executable_ordinary_root_guard_is_exact504 p key
  have lookup := refined_conflict_decoder_keeps_the_origin_judgment_and_one_empty_token504 s key w.localData
  have sameReader : readGuardedOrdinaryClash504 s key w.localData =
      (checkOrdinaryRootNoWindow504 p key && (checkIndependentClash503 s key && w.localData.isEmpty)) := by
    apply Bool.eq_iff_iff.mpr
    rw [lookup,GuardedOrdinaryClash504,Bool.and_eq_true,Bool.and_eq_true,List.isEmpty_iff,good,direct]
    exact ⟨fun ⟨⟨collision,scope⟩,empty⟩ => ⟨scope,collision,empty⟩,
      fun ⟨scope,collision,empty⟩ => ⟨⟨collision,scope⟩,empty⟩⟩
  cases raw : checkG06ActualRawRoot498 p <;>
    simp [scopedG06Envelope504,checkG06ConcreteEnvelope499,checkG06DispatchEnvelope499,checkG06LocalWire498,
      attached,raw,checkOrdinaryRootClash504,sameReader]

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
