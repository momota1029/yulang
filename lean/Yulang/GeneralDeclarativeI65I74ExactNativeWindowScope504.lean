import Yulang.GeneralDeclarativeI65I74NativeCaptureBoundedReplay504
import Yulang.GeneralDeclarativeI65I74ShapeGuardedSourceClash504

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeI65 (Origin ModeWindow)
open GeneralDeclarationPatterns (Pattern normalize)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarations (Declaration)
open GeneralNominalCenteredHeadMatExpressions (Expr translate)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open CandidateTape485 (OriginalRosterCell485)
open RetainedFull445 (FullProblem)
open G06Scope498

def checkDeepCompatibleNativePair504 (s : GeneralDeclarativeI65.State)
    (a : Capture) (p : Pattern) (i j : Nat) : Bool :=
  checkG06ModeWindow499 s a p i j &&
    match readG06NativeSourcePair499 s a p i j with
    | none => false
    | some (lo,hi) => someOriginalNativeDeepRead504 s false (normalize p) lo.endpoint hi.endpoint

def anyDeepCompatibleNativeWindow504 (s : GeneralDeclarativeI65.State)
    (a : Capture) (p : Pattern) : Bool :=
  let slots := List.range s.origins.length
  slots.any fun i => slots.any fun j => checkDeepCompatibleNativePair504 s a p i j

private theorem exact_window_origin_indices_are_in_range504 {s : GeneralDeclarativeI65.State}
    {a : Capture} {p : Pattern} {i j : Nat} {lo hi : Origin}
    (read : readG06NativeSourcePair499 s a p i j = some (lo,hi)) :
    i < s.origins.length ∧ j < s.origins.length := by
  unfold readG06NativeSourcePair499 at read
  change (s.origins[i]?.bind fun l => s.origins[j]?.bind fun h =>
    if checkG06NativeEndpoints499 a s p l h then some (l,h) else none) = some (lo,hi) at read
  obtain ⟨x,first,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨y,last,_⟩ := Option.bind_eq_some_iff.mp read
  exact ⟨(List.getElem?_eq_some_iff.mp first).1,(List.getElem?_eq_some_iff.mp last).1⟩

theorem exact_native_window_scan_reflects_original_deep_availability504
    (s : GeneralDeclarativeI65.State) (a : Capture) (p : Pattern) :
    anyDeepCompatibleNativeWindow504 s a p = true ↔
      ∃ window : ModeWindow s a p,
        ∃ capture bindings, Nonempty (DeepRead s capture false (normalize p)
          window.lower.endpoint window.upper.endpoint bindings) := by
  simp only [anyDeepCompatibleNativeWindow504,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨i,_,j,_,yes⟩
    obtain ⟨checked,hShape⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨w,reads⟩ := checked_g06_declared_window_stays_at_the_two_indexed_origins499 s a p i j checked
    apply Exists.intro w
    apply (some_original_native_deep_read_is_exact504 ..).mp
    simpa [checkDeepCompatibleNativePair504,reads] using hShape
  · rintro ⟨w,hShape⟩
    obtain ⟨i,j,read,mode⟩ := every_original_g06_mode_window_has_exact_indexed_replay499 w
    have within := exact_window_origin_indices_are_in_range504 read
    have exactRead := (some_original_native_deep_read_is_exact504 ..).mpr hShape
    exact ⟨i,within.1,j,within.2,by simp [checkDeepCompatibleNativePair504,read,mode,exactRead]⟩

theorem a_negative_exact_window_scan_excludes_every_original_declared_read504
    {s : GeneralDeclarativeI65.State} {a : Capture} {p : Pattern}
    (failure : anyDeepCompatibleNativeWindow504 s a p = false)
    (capture : Nat → Capture) (w : ModeWindow s a p) (bindings : List Binding)
    (deep : DeepRead s capture false (normalize p) w.lower.endpoint w.upper.endpoint bindings) : False := by
  have hit := (exact_native_window_scan_reflects_original_deep_availability504 s a p).mpr
    ⟨w,capture,bindings,⟨deep⟩⟩
  rw [failure] at hit
  contradiction

theorem negative_shape_scan_implies_negative_exact_native_scan504
    {s : GeneralDeclarativeI65.State} {a : Capture} {p : Pattern}
    (failure : anyShapeCompatibleNativeWindow504 s a p = false) :
    anyDeepCompatibleNativeWindow504 s a p = false := by
  cases h : anyDeepCompatibleNativeWindow504 s a p
  · rfl
  · obtain ⟨w,capture,bindings,⟨d⟩⟩ :=
      (exact_native_window_scan_reflects_original_deep_availability504 s a p).mp h
    exact False.elim (no_compatible_window_rules_out_all_actual_native_reads504 failure capture w bindings d)

def checkNoActualNativeOnOriginal504 (p : FullProblem) (key : G06ConflictKey498) : Bool :=
  match readOrdinaryRoot504 p key with
  | none => false
  | some (pat,arg,_) => !anyDeepCompatibleNativeWindow504 p.old.state.core arg pat

def ExactNativeExclusionOnOriginal504 (p : FullProblem) (key : G06ConflictKey498) (d : Declaration) : Prop :=
  let cur := p.old.state.core.current
  ∃ (pat : Pattern) (arg : Capture) (code : Expr),
    d.head[key.headArgument]? = some pat ∧
    p.old.root.demand.arguments[key.headArgument]? = some arg ∧
    captureKey498 arg = key.originalArgument ∧
    translate (authoredRegistry cur).constructors
      (interpretation cur.environment.source.snapshot) pat = some code ∧
    anyDeepCompatibleNativeWindow504 p.old.state.core arg pat = false

theorem exact_native_exclusion_preserves_the_original_cell504 (p : FullProblem) (key : G06ConflictKey498) :
    checkNoActualNativeOnOriginal504 p key = true ↔
    ∃ d, OriginalRosterCell485 p key.index (key.ordinal,d) ∧
      ExactNativeExclusionOnOriginal504 p key d := by
  constructor
  · intro yes
    cases read : readOrdinaryRoot504 p key with
    | none => simp [checkNoActualNativeOnOriginal504,read] at yes
    | some data =>
      obtain ⟨pat,arg,code⟩ := data
      obtain ⟨d,roster,pAt,aAt,address,compiled⟩ := (exact_root_locator504 ..).mp read
      exact ⟨d,roster,pat,arg,code,pAt,aAt,address,compiled,
        by simpa [checkNoActualNativeOnOriginal504,read] using yes⟩
  · rintro ⟨d,roster,pat,arg,code,pAt,aAt,address,compiled,absent⟩
    have read := (exact_root_locator504 p key pat arg code).mpr ⟨d,roster,pAt,aAt,address,compiled⟩
    simp [checkNoActualNativeOnOriginal504,read,absent]

theorem exact_native_exclusion_is_a_semantic_source_scope504
    {p : FullProblem} {key : G06ConflictKey498} {d : Declaration}
    (guard : ExactNativeExclusionOnOriginal504 p key d) : NoCompatibleDeclaredHead504 p key d := by
  obtain ⟨pat,arg,code,pAt,aAt,address,compiled,absent⟩ := guard
  exact ⟨pat,arg,code,pAt,aAt,address,compiled,
    a_negative_exact_window_scan_excludes_every_original_declared_read504 absent⟩

theorem exact_native_exclusion_supplies_original_G06_and_G05_meaning504
    {p : FullProblem} (s : SourceLedger502 p) :
    G06ConflictInputExact498 s.backed (readClashWithScope504 s (checkNoActualNativeOnOriginal504 p))
      (SelectedClashWithScope504 s (ExactNativeExclusionOnOriginal504 p)) ∧
    ∀ key token, readClashWithScope504 s (checkNoActualNativeOnOriginal504 p) key token = true →
      ∀ m, FitsFull p.state m → ∃ d, LocalModelEvidence502 s m key.index key.ordinal d .rigidMismatch := by
  refine ⟨an_independently_justified_scope_supplies_the_old_G06_conflict_interface504 s _
    (exact_native_exclusion_preserves_the_original_cell504 p)
    (fun _ _ roster clash inside m fit =>
      an_original_clash_with_no_compatible_declared_head_refutes_that_model_head504 roster clash
        (exact_native_exclusion_is_a_semantic_source_scope504 inside) m fit),?_⟩
  intro key token hit m fit
  obtain ⟨⟨known,d,roster,inside⟩,_⟩ :=
    (an_exact_scope_guard_filters_only_the_original_typed_keys504 s _
      (exact_native_exclusion_preserves_the_original_cell504 p) key token).mp hit
  exact ⟨d,roster,an_original_clash_with_no_compatible_declared_head_refutes_that_model_head504
    roster known (exact_native_exclusion_is_a_semantic_source_scope504 inside) m fit.1⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
