import Yulang.GeneralDeclarativeI65I74OrdinaryRecordPathGuard504
import Yulang.GeneralDeclarativeI65I74ScopedClashReceipt504

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeI65 (deep_heads_sound)
open GeneralDeclarations (Declaration)
open RetainedFull445 (FullProblem)
open CandidateTape485 (OriginalRosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open G06Scope498

/-- A guard strengthens, rather than silently redefining, the original
structural judgment. It cannot introduce a new conflict key or a new token. -/
def SelectedClashWithScope504 {p : FullProblem} (s : SourceLedger502 p)
    (scope : G06ConflictKey498 → Declaration → Prop) (key : G06ConflictKey498) : Prop :=
  KnownClash502 s key ∧
    ∃ d, OriginalRosterCell485 p key.index (key.ordinal,d) ∧ scope key d

def readClashWithScope504 {p : FullProblem} (s : SourceLedger502 p)
    (select : G06ConflictKey498 → Bool) : G06ReadConflict498 :=
  fun key token => select key && readClashReceipt502 (executableClashCatalogue503 s) key token

theorem an_exact_scope_guard_filters_only_the_original_typed_keys504
    {p : FullProblem} (s : SourceLedger502 p) {scope : G06ConflictKey498 → Declaration → Prop}
    (select : G06ConflictKey498 → Bool)
    (fixture : ∀ key, select key = true ↔
      ∃ d, OriginalRosterCell485 p key.index (key.ordinal,d) ∧ scope key d)
    (key : G06ConflictKey498) (token : List Nat) :
    readClashWithScope504 s select key token = true ↔
      SelectedClashWithScope504 s scope key ∧ token = [] := by
  rw [readClashWithScope504,Bool.and_eq_true,fixture,
    the_executable_catalogue_feeds_the_original_key_decoder_exactly503,SelectedClashWithScope504]
  exact ⟨fun ⟨scope,clash,t⟩ => ⟨⟨clash,scope⟩,t⟩,fun ⟨⟨clash,scope⟩,t⟩ => ⟨scope,clash,t⟩⟩

/-- The local model rule is independent of receipt filtering. Its premise
must hold in the actual old Fits, before any retained equation is read. -/
theorem an_independently_justified_scope_supplies_the_old_G06_conflict_interface504
    {p : FullProblem} (s : SourceLedger502 p) {scope : G06ConflictKey498 → Declaration → Prop}
    (select : G06ConflictKey498 → Bool)
    (fixture : ∀ key, select key = true ↔
      ∃ d, OriginalRosterCell485 p key.index (key.ordinal,d) ∧ scope key d)
    (semantic : ∀ key d, OriginalRosterCell485 p key.index (key.ordinal,d) →
      KnownClash502 s key → scope key d → ∀ m : I72.Model,
      Fits p.old.state m → ¬ ModelHead502 p m d) :
    G06ConflictInputExact498 s.backed (readClashWithScope504 s select) (SelectedClashWithScope504 s scope) := by
  have decode := an_exact_scope_guard_filters_only_the_original_typed_keys504 s select fixture
  constructor
  · intro key
    exact ⟨fun yes => ⟨[],(decode key []).mpr ⟨yes,rfl⟩⟩,
      fun ⟨token,yes⟩ => ((decode key token).mp yes).1⟩
  · intro key claim
    obtain ⟨clash,d,roster,inside⟩ := claim
    have whole := clash
    obtain ⟨d',pat,arg,_,_,_,roster',e1,e2,e3,_,_,_,_,backed,link,typed,distinct⟩ := clash
    have eq : d = d' := congrArg Prod.snd
      (Option.some.inj (((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr roster).symm.trans
        ((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr roster')))
    subst d'
    refine ⟨d,pat,arg,roster,e1,e2,e3,backed,link,typed,distinct,fun m fit capture good => ?_⟩
    exact semantic key d roster whole inside m fit ⟨capture,deep_heads_sound good m fit⟩

theorem verified_record_paths_supply_the_original_G06_conflict_interface504
    {p : FullProblem} (s : SourceLedger502 p) :
    G06ConflictInputExact498 s.backed (readClashWithScope504 s (checkCheckedRecordLocation504 p))
      (SelectedClashWithScope504 s (OrdinaryRecordPath504 p)) :=
  an_independently_justified_scope_supplies_the_old_G06_conflict_interface504 s _
    (actual_record_location_guard_is_exact504 p)
    (fun _ _ _ clash inside m fit => backed_shared_record_clash_has_no_model_head_in_any_old_fit504 clash inside m fit)

theorem the_same_record_receipt_supplies_actual_G05_mismatch_in_each_full_fit504
    {p : FullProblem} (s : SourceLedger502 p) (key : G06ConflictKey498) (token : List Nat)
    (hit : readClashWithScope504 s (checkCheckedRecordLocation504 p) key token = true)
    (m : I72.Model) (fit : FitsFull p.state m) :
    ∃ d, LocalModelEvidence502 s m key.index key.ordinal d .rigidMismatch := by
  obtain ⟨⟨clash,d,roster,inside⟩,_⟩ :=
    (an_exact_scope_guard_filters_only_the_original_typed_keys504 s _ (actual_record_location_guard_is_exact504 p) key token).mp hit
  exact ⟨d,roster,backed_shared_record_clash_has_no_model_head_in_any_old_fit504 clash inside m fit.1⟩

def recordG06Envelope504 {p : FullProblem} (s : SourceLedger502 p) :=
  checkG06ConcreteEnvelope499 p s.table (readSourceFrame502 s)
    (readClashWithScope504 s (checkCheckedRecordLocation504 p))

theorem checked_record_envelope_preserves_actual_raw_where_and_model_meaning504
    {p : FullProblem} (s : SourceLedger502 p) (r : G06Report498) (w : G06FiniteWitness498)
    (accepted : recordG06Envelope504 s (.inr r) (.inr w) = true)
    (m : I72.Model) (fit : Fits p.old.state m) :
    G06OriginalModelEvidence498 m s.allowed r :=
  (concrete_g06_local_entry_retains_original_where_meaning_in_each_fit499
    (independent_source_rows_supply_the_exact_G06_support_table502 s)
    (the_original_frame_list_decoder_has_exact_independent_authority502 s)
    (verified_record_paths_supply_the_original_G06_conflict_interface504 s)
    r w accepted).2 m fit

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
