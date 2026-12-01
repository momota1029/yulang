import Yulang.GeneralDeclarativeI65I74RecordProbeModelTransport504
import Yulang.GeneralDeclarativeI65I74FilteredPairedWorklist504

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeI65 (DeepHeadMeaning ModeWindow)
open GeneralDeclarativeHead320 (Equation environment)
open GeneralDeclarations (Declaration)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarativeWhere319 (Capture variables)
open GeneralNominalCenteredHeadMatExpressions (Expr translate)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_trans)
open GeneralNominalCenteredHeadMatCompilerSemantics (compiled_normalized)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open GeneralDictionaryInspectionHeads215 (Tagged tagged_equivalent tag_subtype)
open CommonNominalFullCarrier (subtype_refl)
open CommonRoleOutermostResolver (All₂)
open OpenTail414 (exactExpressionHead496 exact_expression_head_is_semantically_tagged496)
open CandidateTape485 (OriginalRosterCell485)
open GeneralDeclarativeWitnessLiteral349 (eqExpr eq_expr)
open RetainedFull445 (FullProblem)
open G06Scope498

def onlyRecordField504 : OriginProbeStep502 → Bool
  | .field _ => true
  | _ => false

theorem record_filter_keeps_exactly_the_record_field_actions504 (action : OriginProbeStep502) :
    onlyRecordField504 action = true ↔ IsRecordFieldAction504 action := by
  cases action <;> simp [onlyRecordField504,IsRecordFieldAction504]

def OrdinaryRecordPath504 (p : FullProblem) (key : G06ConflictKey498)
    (d : Declaration) : Prop :=
  let cur := p.old.state.core.current
  ∃ (pat : Pattern) (arg : Capture) (code leaf : Expr) (path : List OriginProbeStep502),
    d.head[key.headArgument]? = some pat ∧
    p.old.root.demand.arguments[key.headArgument]? = some arg ∧
    captureKey498 arg = key.originalArgument ∧
    ¬ Nonempty (ModeWindow p.old.state.core arg pat) ∧
    translate (authoredRegistry cur).constructors
      (interpretation cur.environment.source.snapshot) pat = some code ∧
    exactExpressionHead496 leaf = some key.expected ∧
    OriginProbe502 [] code path leaf ∧
    OriginProbe502 cur.ordinary.equations (.variable arg.center) path (.variable key.originalSite) ∧
    ∀ step ∈ path, IsRecordFieldAction504 step

def checkCheckedRecordLocation504 (p : FullProblem) (key : G06ConflictKey498) : Bool :=
  match readOrdinaryRoot504 p key with
  | none => false
  | some (pat,arg,code) =>
    (!anyAuthorisedNativeWindow504 p.old.state.core arg pat) &&
      (filteredPairedOriginSearch504 onlyRecordField504 p.old.state.core.current.ordinary.equations
        (code,.variable arg.center)).any (fun (leaf,actual) =>
          decide (exactExpressionHead496 leaf = some key.expected) && eqExpr actual (.variable key.originalSite))

theorem actual_record_location_guard_is_exact504 (p : FullProblem) (key : G06ConflictKey498) :
    checkCheckedRecordLocation504 p key = true ↔
    ∃ d, OriginalRosterCell485 p key.index (key.ordinal,d) ∧ OrdinaryRecordPath504 p key d := by
  constructor
  · intro yes
    cases read : readOrdinaryRoot504 p key with
    | none => simp [checkCheckedRecordLocation504,read] at yes
    | some tuple =>
      obtain ⟨pat,arg,code⟩ := tuple
      obtain ⟨d,roster,hPat,hArg,address,translation⟩ := (exact_root_locator504 ..).mp read
      simp only [checkCheckedRecordLocation504,read,Bool.and_eq_true,Bool.not_eq_true'] at yes
      obtain ⟨⟨leaf,actual⟩,reached,found⟩ := List.any_eq_true.mp yes.2
      simp only [Bool.and_eq_true,decide_eq_true_eq,eq_expr] at found
      obtain ⟨typed,rfl⟩ := found
      obtain ⟨path,written,physical,allowed⟩ :=
        (finite_filtered_search_is_exact_for_identical_allowed_action_paths504 ..).mp reached
      exact ⟨d,roster,pat,arg,code,leaf,path,hPat,hArg,address,
        (false_native_window_search_excludes_exactly_the_original_window504 ..).mp yes.1,
        translation,typed,written,physical,fun step h => (record_filter_keeps_exactly_the_record_field_actions504 step).mp (allowed step h)⟩
  · rintro ⟨d,roster,pat,arg,code,leaf,path,hPat,hArg,address,noNative,translation,typed,written,physical,allowed⟩
    have read := (exact_root_locator504 p key pat arg code).mpr ⟨d,roster,hPat,hArg,address,translation⟩
    have hNative := (false_native_window_search_excludes_exactly_the_original_window504 ..).mpr noNative
    have reaches := (finite_filtered_search_is_exact_for_identical_allowed_action_paths504
      onlyRecordField504 p.old.state.core.current.ordinary.equations (code,.variable arg.center)
      (leaf,.variable key.originalSite)).mpr ⟨path,written,physical,
        fun step hit => (record_filter_keeps_exactly_the_record_field_actions504 _).mpr (allowed step hit)⟩
    simp only [checkCheckedRecordLocation504,read,hNative,Bool.not_false,Bool.true_and]
    exact List.any_eq_true.mpr ⟨(leaf,.variable key.originalSite),reaches,by simp [typed,eq_expr]⟩

theorem a_zero_action_root_is_a_special_case_of_the_paired_record_guard504
    {p : FullProblem} {key : G06ConflictKey498} {d : Declaration}
    (root : OrdinaryRootNoWindow504 p key d) : OrdinaryRecordPath504 p key d := by
  obtain ⟨pat,arg,code,pAt,aAt,address,notNative,compiled,typed,trace⟩ := root
  exact ⟨pat,arg,code,code,[],pAt,aAt,address,notNative,compiled,typed,.here,trace,
    fun _ impossible => False.elim (List.not_mem_nil impossible)⟩

theorem every_model_head_on_a_shared_record_path_has_the_expected_tag_at_the_real_site504
    {p : FullProblem} {key : G06ConflictKey498} {d : Declaration}
    (scope : OrdinaryRecordPath504 p key d) (m : I72.Model) (fit : Fits p.old.state m) :
    ModelHead502 p m d → Tagged (m.assignment key.originalSite).1 key.expected := by
  rintro ⟨capture,all⟩
  obtain ⟨pat,arg,code,leaf,path,pAt,aAt,_,noWindow,compiled,typed,source,physical,allowed⟩ := scope
  have selected := heads_at_index504 all key.headArgument aAt pAt
  cases selected with
  | declared _ _ => exact False.elim (noWindow ⟨by assumption⟩)
  | ordinary proof =>
      have normal := compiled_normalized (variables := variables capture m.assignment) compiled
      have valueAt := eqv_trans proof.1 ⟨normal.2,normal.1⟩
      have follows := shared_record_path_preserves_equivalent_interpretations504 m.assignment fit.1.1
        (variables capture m.assignment) physical allowed source ⟨valueAt.2,valueAt.1⟩
      exact tagged_equivalent ⟨follows.2,follows.1⟩ (exact_expression_head_is_semantically_tagged496 typed _ _)

theorem backed_shared_record_clash_has_no_model_head_in_any_old_fit504
    {p : FullProblem} {s : SourceLedger502 p} {key : G06ConflictKey498} {d : Declaration}
    (clash : KnownClash502 s key) (scope : OrdinaryRecordPath504 p key d)
    (m : I72.Model) (fit : Fits p.old.state m) :
    ¬ ModelHead502 p m d := by
  intro h
  have expected := every_model_head_on_a_shared_record_path_has_the_expected_tag_at_the_real_site504 scope m fit h
  have found := a_known_rigid_clash_gives_the_found_tag_at_the_real_physical_site_in_every_old_fit503 clash m fit
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,distinct⟩ := clash
  exact distinct (tag_subtype found expected (subtype_refl _))

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
