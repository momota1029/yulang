import Yulang.GeneralDeclarativeI65I74GuardedSourceSupply507

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open RetainedFull445 (FullProblem)
open GeneralDeclarations (Declaration)
open CandidateTape485 (OriginalRosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open G06Scope498

theorem original_native_scan_absence_iff_no_actual_source_read507
    (p : FullProblem) (key : G06ConflictKey498) (d : Declaration) :
    ExactNativeExclusionOnOriginal504 p key d ↔ NoCompatibleDeclaredHead504 p key d := by
  refine ⟨exact_native_exclusion_is_a_semantic_source_scope504,?_⟩
  rintro ⟨pat,arg,code,hp,ha,keys,tr,noNative⟩
  refine ⟨pat,arg,code,hp,ha,keys,tr,?_⟩
  cases h : anyDeepCompatibleNativeWindow504 p.old.state.core arg pat with
  | false => rfl
  | true =>
    obtain ⟨window,capture,bindings,⟨positive⟩⟩ :=
      (exact_native_window_scan_reflects_original_deep_availability504 ..).mp h
    exact False.elim (noNative capture window bindings positive)

theorem exact_guard_is_about_the_same_original_cell_and_no_possible_capture507
    (p : FullProblem) (key : G06ConflictKey498) :
    checkNoActualNativeByBinderEnds505 p key = true ↔
      ∃ d, OriginalRosterCell485 p key.index (key.ordinal,d) ∧ NoCompatibleDeclaredHead504 p key d := by
  rw [optimized_native_exclusion_preserves_the_original_selected_cell505,
    exact_native_exclusion_preserves_the_original_cell504]
  exact exists_congr (fun d => and_congr_right (fun _ => original_native_scan_absence_iff_no_actual_source_read507 p key d))

theorem checked_clash_receipt_exactly_iff_its_guarded_old_source_meaning507
    {p : FullProblem} (s : SourceLedger502 p) (key : G06ConflictKey498) (token : List Nat) :
    readGuardedSourceClash507 s key token = true ↔ GuardedSourceClash507 s key ∧ token = [] :=
  an_exact_scope_guard_filters_only_the_original_typed_keys504 s _
    (exact_guard_is_about_the_same_original_cell_and_no_possible_capture507 p) key token

theorem guarded_source_clash_refutes_the_same_actual_head_in_every_old_fit507
    {p : FullProblem} {s : SourceLedger502 p} {key : G06ConflictKey498} {d : Declaration}
    (cell : OriginalRosterCell485 p key.index (key.ordinal,d))
    (clash : GuardedSourceClash507 s key) (m : I72.Model) (fit : Fits p.old.state m) :
    ¬ ModelHead502 p m d := by
  obtain ⟨known,t,other,scope⟩ := clash
  have eq : t = d := congrArg Prod.snd (Option.some.inj
    (((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr other).symm.trans
      ((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr cell)))
  subst t
  exact an_original_clash_with_no_compatible_declared_head_refutes_that_model_head504
    cell known scope m fit

theorem unconditionally_guarded_conflict_supplies_original_G06_interface507
    {p : FullProblem} (s : SourceLedger502 p) :
    G06ConflictInputExact498 s.backed (readGuardedSourceClash507 s) (GuardedSourceClash507 s) :=
  an_independently_justified_scope_supplies_the_old_G06_conflict_interface504 s _
    (exact_guard_is_about_the_same_original_cell_and_no_possible_capture507 p)
    (fun _key _d cell known scope m fit =>
      an_original_clash_with_no_compatible_declared_head_refutes_that_model_head504 cell known scope m fit)

theorem every_guarded_source_ledger_has_both_original_model_ranges507
    {p : FullProblem} (s : SourceLedger502 p) : SourceModelSound507 s := by
  constructor
  · intro m fit i ord d roster clash
    obtain ⟨key,hix,hord,known⟩ := clash
    have anchor : OriginalRosterCell485 p key.index (key.ordinal,d) := by simpa only [hix,hord] using roster
    exact guarded_source_clash_refutes_the_same_actual_head_in_every_old_fit507 anchor known m fit.1
  · intro key clash d cell m fit c head
    exact guarded_source_clash_refutes_the_same_actual_head_in_every_old_fit507 cell clash m fit
      ⟨c,GeneralDeclarativeI65.deep_heads_sound head m fit⟩

theorem withheld_clash_cannot_complete_an_unrestricted_old_conflict_domain507
    {p : FullProblem} (s : SourceLedger502 p) (key : G06ConflictKey498)
    (old : KnownClash502 s key) (withheld : ¬ GuardedSourceClash507 s key) :
    ¬ G06ConflictInputExact498 s.backed (readGuardedSourceClash507 s) (KnownClash502 s) := by
  intro assumed
  obtain ⟨token,found⟩ := (assumed.1 key).mp old
  exact withheld ((checked_clash_receipt_exactly_iff_its_guarded_old_source_meaning507 s key token).mp found).1

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
