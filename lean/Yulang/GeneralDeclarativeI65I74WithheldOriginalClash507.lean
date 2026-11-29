import Yulang.GeneralDeclarativeI65I74GuardedSourceClashExact507

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open RetainedFull445 (FullProblem)
open GeneralDeclarations (Declaration)
open GeneralDeclarationPatterns (Pattern normalize)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeI65 (ModeWindow DeepRead Binding)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open G06Scope498

/-- Explanatory information only: the physical key already has the old
ordinary clash, and an actual native source read exists exactly there.
Do not interpret this as a candidate or demand status. -/
def WithheldOriginalClash507 {p : FullProblem} (s : SourceLedger502 p)
    (key : G06ConflictKey498) : Prop :=
  KnownClash502 s key ∧
  ∃ (pat : Pattern) (arg : Capture) (code : Expr),
    readOrdinaryRoot504 p key = some (pat,arg,code) ∧
    ∃ (w : ModeWindow p.old.state.core arg pat) (c : Nat → Capture) (ls : List Binding),
      Nonempty (DeepRead p.old.state.core c false (normalize pat) w.lower.endpoint w.upper.endpoint ls)

def checkWithheldOriginalClash507 {p : FullProblem} (s : SourceLedger502 p)
    (key : G06ConflictKey498) : Bool :=
  checkIndependentClash503 s key &&
    match readOrdinaryRoot504 p key with
    | none => false
    | some (pat,arg,_) => anyBinderEndpointNativeWindow505 p.old.state.core arg pat

theorem withheld_original_clash_check_has_real_same_site_native_witness507
    {p : FullProblem} (s : SourceLedger502 p) (key : G06ConflictKey498) :
    checkWithheldOriginalClash507 s key = true ↔ WithheldOriginalClash507 s key := by
  unfold checkWithheldOriginalClash507 WithheldOriginalClash507
  rw [Bool.and_eq_true,the_computable_source_clash_test_is_exact_for_every_independent_ledger503]
  apply and_congr_right
  intro _
  cases read : readOrdinaryRoot504 p key with
  | none => simp
  | some x =>
    rcases x with ⟨pat,arg,code⟩
    change anyBinderEndpointNativeWindow505 p.old.state.core arg pat = true ↔ _
    rw [the_compiled_binder_scan_preserves_all_original_windows_exactly505,
      exact_native_window_scan_reflects_original_deep_availability504]
    constructor
    · intro h
      exact ⟨pat,arg,code,rfl,h⟩
    · rintro ⟨pat',arg',code',same,h⟩
      cases same
      exact h

private theorem every_actual_old_clash_key_can_find_its_original_location507
    {p : FullProblem} {s : SourceLedger502 p} {key : G06ConflictKey498}
    (old : KnownClash502 s key) : ∃ pat arg code, readOrdinaryRoot504 p key = some (pat,arg,code) := by
  obtain ⟨d,pat,arg,code,_,_,cell,hp,ha,k,tr,_⟩ := old
  exact ⟨pat,arg,code,(exact_root_locator504 p key pat arg code).mpr ⟨d,cell,hp,ha,k,tr⟩⟩

/-- Each old typed clash is either issued by the scoped reader, or has a
real old native witness at the same key. The partition does not cover all
candidate cases; it covers the already independently backed old clashes. -/
theorem every_old_physical_clash_is_issued_or_withheld_for_actual_native_read507
    {p : FullProblem} (s : SourceLedger502 p) (key : G06ConflictKey498)
    (old : KnownClash502 s key) : GuardedSourceClash507 s key ∨ WithheldOriginalClash507 s key := by
  obtain ⟨pat,arg,code,read⟩ := every_actual_old_clash_key_can_find_its_original_location507 old
  cases codeTest : anyBinderEndpointNativeWindow505 p.old.state.core arg pat with
  | true =>
    have typed := (the_computable_source_clash_test_is_exact_for_every_independent_ledger503 s key).mpr old
    exact .inr ((withheld_original_clash_check_has_real_same_site_native_witness507 s key).mp
      (by simp [checkWithheldOriginalClash507,typed,read,codeTest]))
  | false =>
    have scope : checkNoActualNativeByBinderEnds505 p key = true := by
      simp [checkNoActualNativeByBinderEnds505,read,codeTest]
    exact .inl ⟨old,(exact_guard_is_about_the_same_original_cell_and_no_possible_capture507 p key).mp scope⟩

theorem no_old_clash_is_both_issued_and_withheld507
    {p : FullProblem} (s : SourceLedger502 p) (key : G06ConflictKey498)
    (issued : GuardedSourceClash507 s key) (held : WithheldOriginalClash507 s key) : False := by
  obtain ⟨_,pat,arg,code,read,window,c,ls,⟨good⟩⟩ := held
  have guard := (exact_guard_is_about_the_same_original_cell_and_no_possible_capture507 p key).mpr issued.2
  have seen : anyDeepCompatibleNativeWindow504 p.old.state.core arg pat = true :=
    (exact_native_window_scan_reflects_original_deep_availability504 ..).mpr ⟨window,c,ls,⟨good⟩⟩
  simp [checkNoActualNativeByBinderEnds505,read,the_compiled_binder_scan_preserves_all_original_windows_exactly505,
    seen] at guard

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
