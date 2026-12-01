import Yulang.GeneralDeclarativeI65I74GuardedSupplyWitness507
import Yulang.GeneralDeclarativeI65I74G06ConcreteEntry499

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open RetainedFull445 (FullProblem)
open GeneralDeclarations (Declaration)
open CandidateTape485
open G06Scope498

theorem guarded_G05_meaning_only_withholds_old_positive_mismatches507
    {p : FullProblem} (s : SourceLedger502 p) (i ord : Nat) (d : Declaration) (v : G05LocalVerdict487)
    (h : GuardedLocalVerdict507 s i ord d v) : LocalVerdict502 s i ord d v := by
  cases v with
  | rigidMatch => exact h
  | unresolved => exact h
  | rigidMismatch =>
    obtain ⟨cell,key,ix,order,guarded⟩ := h
    exact ⟨cell,key,ix,order,guarded.1⟩

theorem non_mismatch_G05_local_meanings_are_verbatim_legacy_ones507
    {p : FullProblem} (s : SourceLedger502 p) (i ord : Nat) (d : Declaration) (v : G05LocalVerdict487)
    (notMismatch : v ≠ .rigidMismatch) :
    GuardedLocalVerdict507 s i ord d v ↔ LocalVerdict502 s i ord d v := by
  cases v with
  | rigidMatch => rfl
  | unresolved => rfl
  | rigidMismatch => exact False.elim (notMismatch rfl)

/-- Opt-in proof entry for the new scoped input only. This does not replace
the old concrete checker or any default resolver. -/
def checkGuardedSupplyEnvelope507 {p : FullProblem} (s : SourceLedger502 p) :=
  checkG06ConcreteEnvelope499 p s.table (readSourceFrame502 s) (readGuardedSourceClash507 s)

theorem guarded_supply_envelope_sound_and_complete_only_for_its_new_g06_input507
    {p : FullProblem} (s : SourceLedger502 p) (r : G06Report498) :
    (∃ w, checkGuardedSupplyEnvelope507 s (.inr r) (.inr w) = true) ↔
      G06LocalMeaning498 s.backed s.allowed (GuardedSourceClash507 s) r :=
  concrete_g06_local_entry_has_exact_original_wire_iff499
    (independent_source_rows_supply_the_exact_G06_support_table502 s)
    (the_original_frame_list_decoder_has_exact_independent_authority502 s)
    (unconditionally_guarded_conflict_supplies_original_G06_interface507 s) r

theorem guard_does_not_change_a_non_mismatch_G06_lane507
    {p : FullProblem} (s : SourceLedger502 p) (base : G06ReadConflict498)
    (r : G06Report498) (w : G06FiniteWitness498)
    (nonClash : ∀ key, r ≠ .positiveMismatch key) :
    checkGuardedSupplyEnvelope507 s (.inr r) (.inr w) =
      checkG06ConcreteEnvelope499 p s.table (readSourceFrame502 s) base (.inr r) (.inr w) := by
  cases r with
  | positiveMismatch key => exact False.elim (nonClash key rfl)
  | rawRoot | delayed | ready =>
    cases root : checkG06ActualRawRoot498 p <;>
      cases att : (GeneralDeclarativeWitnessOrigins350.attach p.old.state.core.current.ordinary s.table).isSome <;>
      simp [checkGuardedSupplyEnvelope507,checkG06ConcreteEnvelope499,checkG06DispatchEnvelope499,
        checkG06LocalWire498,root,att]

theorem actual_raw_K2_keeps_priority_over_the_guarded_clash507
    {p : FullProblem} (s : SourceLedger502 p) (cycle : RootCycle p.old.state p.old.root)
    (key : G06ConflictKey498) (w : G06FiniteWitness498) :
    checkGuardedSupplyEnvelope507 s (.inr (.positiveMismatch key)) (.inr w) = false :=
  (actual_raw_root_k2_is_both_exact_and_prioritized_by_concrete_entry499
    p s.table (readSourceFrame502 s) (readGuardedSourceClash507 s)).2 cycle _ _ (by intro impossible; cases impossible)

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
