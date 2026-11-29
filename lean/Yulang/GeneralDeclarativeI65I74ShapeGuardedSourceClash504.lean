import Yulang.GeneralDeclarativeI65I74NativeShapeWindow504

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWhere319 (Capture)
open GeneralNominalCenteredHeadMatExpressions (Expr translate)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open CandidateTape485 (OriginalRosterCell485)
open RetainedFull445 (FullProblem)
open G06Scope498

def ShapeExcludesNativeOnOriginal504 (p : FullProblem) (key : G06ConflictKey498) (d : Declaration) : Prop :=
  let cur := p.old.state.core.current
  ∃ (pat : Pattern) (arg : Capture) (code : Expr),
    d.head[key.headArgument]? = some pat ∧
    p.old.root.demand.arguments[key.headArgument]? = some arg ∧
    captureKey498 arg = key.originalArgument ∧
    translate (authoredRegistry cur).constructors
      (interpretation cur.environment.source.snapshot) pat = some code ∧
    anyShapeCompatibleNativeWindow504 p.old.state.core arg pat = false

def checkShapeExcludesNativeOnOriginal504 (p : FullProblem) (key : G06ConflictKey498) : Bool :=
  match readOrdinaryRoot504 p key with
  | none => false
  | some (pat,arg,_) => !anyShapeCompatibleNativeWindow504 p.old.state.core arg pat

theorem the_shape_guard_is_exact_for_its_conservative_original_scope504 (p : FullProblem) (key : G06ConflictKey498) :
    checkShapeExcludesNativeOnOriginal504 p key = true ↔
    ∃ d, OriginalRosterCell485 p key.index (key.ordinal,d) ∧ ShapeExcludesNativeOnOriginal504 p key d := by
  constructor
  · intro yes
    cases read : readOrdinaryRoot504 p key with
    | none => simp [checkShapeExcludesNativeOnOriginal504,read] at yes
    | some data =>
      obtain ⟨pat,arg,code⟩ := data
      obtain ⟨d,roster,pAt,aAt,address,compiled⟩ := (exact_root_locator504 ..).mp read
      exact ⟨d,roster,pat,arg,code,pAt,aAt,address,compiled,
        by simpa [checkShapeExcludesNativeOnOriginal504,read] using yes⟩
  · rintro ⟨d,roster,pat,arg,code,pAt,aAt,address,compiled,absent⟩
    have read := (exact_root_locator504 p key pat arg code).mpr ⟨d,roster,pAt,aAt,address,compiled⟩
    simp [checkShapeExcludesNativeOnOriginal504,read,absent]

theorem excluding_compatible_shape_need_not_exclude_all_native_windows504
    {p : FullProblem} {key : G06ConflictKey498} {d : Declaration}
    (guard : ShapeExcludesNativeOnOriginal504 p key d) : NoCompatibleDeclaredHead504 p key d := by
  obtain ⟨pat,arg,code,pAt,aAt,address,compiled,absent⟩ := guard
  exact ⟨pat,arg,code,pAt,aAt,address,compiled,no_compatible_window_rules_out_all_actual_native_reads504 absent⟩

theorem the_old_no_window_scope_is_contained_in_the_shape_guard504
    {p : FullProblem} {key : G06ConflictKey498} {d : Declaration}
    (earlier : OrdinaryOnlySourceSite504 p key d) : ShapeExcludesNativeOnOriginal504 p key d := by
  obtain ⟨pat,arg,code,pAt,aAt,address,compiled,noWindow⟩ := earlier
  exact ⟨pat,arg,code,pAt,aAt,address,compiled,
    a_state_without_a_native_window_cannot_have_a_shape_compatible_one504
      ((false_native_window_search_excludes_exactly_the_original_window504 ..).mpr noWindow)⟩

theorem the_shape_guarded_clashes_supply_the_original_G06_input504
    {p : FullProblem} (s : SourceLedger502 p) :
    G06ConflictInputExact498 s.backed (readClashWithScope504 s (checkShapeExcludesNativeOnOriginal504 p))
      (SelectedClashWithScope504 s (ShapeExcludesNativeOnOriginal504 p)) :=
  an_independently_justified_scope_supplies_the_old_G06_conflict_interface504 s _
    (the_shape_guard_is_exact_for_its_conservative_original_scope504 p)
    (fun _ _ roster clash inside m fit =>
      an_original_clash_with_no_compatible_declared_head_refutes_that_model_head504 roster clash
         (excluding_compatible_shape_need_not_exclude_all_native_windows504 inside) m fit)

theorem shape_guarded_clash_gives_the_actual_G05_mismatch_in_any_full_fit504
    {p : FullProblem} (s : SourceLedger502 p) (key : G06ConflictKey498) (token : List Nat)
    (hit : readClashWithScope504 s (checkShapeExcludesNativeOnOriginal504 p) key token = true)
    (m : I72.Model) (fit : FitsFull p.state m) :
    ∃ d, LocalModelEvidence502 s m key.index key.ordinal d .rigidMismatch := by
  obtain ⟨⟨known,d,roster,shape⟩,_⟩ :=
    (an_exact_scope_guard_filters_only_the_original_typed_keys504 s _
      (the_shape_guard_is_exact_for_its_conservative_original_scope504 p) key token).mp hit
  exact ⟨d,roster,an_original_clash_with_no_compatible_declared_head_refutes_that_model_head504 roster known
    (excluding_compatible_shape_need_not_exclude_all_native_windows504 shape) m fit.1⟩

def shapeGuardedG06Envelope504 {p : FullProblem} (s : SourceLedger502 p) :=
  checkG06ConcreteEnvelope499 p s.table (readSourceFrame502 s)
    (readClashWithScope504 s (checkShapeExcludesNativeOnOriginal504 p))

theorem shape_guarded_envelope_keeps_real_G06_meaning_in_every_old_fit504
    {p : FullProblem} (s : SourceLedger502 p) (r : G06Report498) (w : G06FiniteWitness498)
    (accepted : shapeGuardedG06Envelope504 s (.inr r) (.inr w) = true)
    (m : I72.Model) (fit : Fits p.old.state m) :
    G06OriginalModelEvidence498 m s.allowed r :=
  (concrete_g06_local_entry_retains_original_where_meaning_in_each_fit499
    (independent_source_rows_supply_the_exact_G06_support_table502 s)
    (the_original_frame_list_decoder_has_exact_independent_authority502 s)
    (the_shape_guarded_clashes_supply_the_original_G06_input504 s)
    r w accepted).2 m fit

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
