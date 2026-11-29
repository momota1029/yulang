import Yulang.GeneralDeclarativeI65I74OriginalScalarInspection496

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open CommonNominalFullCarrier (Subtype Equivalent)
open CommonNominalFullDemand (Head)
open GeneralNominalMaterialization (Mode)
open GeneralNominalCenteredHeadMatExpressions (Expr value values primitiveValue translate translateMany)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_trans)
open GeneralDictionaryInspectionHeads215 (Tagged tagged_scalar tagged_nominal tagged_equivalent tag_subtype)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeOrigins321 (restriction restrict_models)
open GeneralDeclarativeLowerKnown321 (Alias)
open GeneralDeclarativeWitnessOrigins350 (Table Attached support visible_iff)
open GeneralDeclarations (Declaration)
open RetainedFull445 (FullProblem)
open GeneralDeclarativeI65 (DeepHead)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)

/-- Kept separate from the raw readiness tag. Wrong arities have
bottom denotation, not a semantic constructor head. -/
def exactExpressionHead496 : Expr → Option Head
  | .primitive (.scalar base) [] => some (.base base)
  | .primitive .pair [_,_] => some .pair
  | .primitive .emptyRecord [] | .primitive .exactEmpty [] => some .records
  | .nominal name args => some (.nominal name args.length)
  | .record .. => some .records
  | .variant label _ => some (.variant label)
  | _ => none

theorem exact_expression_head_is_semantically_tagged496 {exp : Expr} {tag : Head}
    (gets : exactExpressionHead496 exp = some tag)
    (vars : Mode → Nat → CommonNominalFullCarrier.Ty) (mode : Mode) : Tagged (value vars mode exp) tag := by
  cases exp with
  | «variable» | join => simp [exactExpressionHead496] at gets
  | nominal name args =>
    have same : Head.nominal name args.length = tag := by simpa [exactExpressionHead496] using gets
    subst tag
    clear gets
    rw [value]
    have length : ((values vars .actual args).map Sum.inl :
      List CommonNominalFullCarrier.Argument).length = args.length := by
      rw [List.length_map]
      induction args with
      | nil => rfl
      | cons x xs ih => simp [values,ih]
    exact length ▸ tagged_nominal _ _
  | record l body tail =>
    have same : Head.records = tag := by simpa [exactExpressionHead496] using gets
    subst tag
    intro env
    rfl
  | variant l body =>
    have same : Head.variant l = tag := by simpa [exactExpressionHead496] using gets
    subst tag
    intro env
    rfl
  | primitive p args =>
    cases p with
    | scalar b =>
      cases args with
      | nil =>
        have same : Head.base b = tag := by simpa [exactExpressionHead496] using gets
        subst tag
        exact tagged_scalar b
      | cons => simp [exactExpressionHead496] at gets
    | pair =>
      rcases args with _|⟨one,_|⟨two,_|_⟩⟩ <;> simp [exactExpressionHead496] at gets
      subst tag
      intro env
      rfl
    | emptyRecord | exactEmpty =>
      cases args with
      | nil =>
        have same : Head.records = tag := by simpa [exactExpressionHead496] using gets
        subst tag
        intro env
        rfl
      | cons => simp [exactExpressionHead496] at gets

def checkBackedTypedNonInt496 (s : GeneralDeclarativeHead320.State) (t : Table) (site : Nat) : Bool :=
  let aliasGraph := projectedAliasGraph496 s t
  (GeneralDeclarativeWitnessOrigins350.visible t).any fun row => aliasGraph site row.left &&
    (exactExpressionHead496 row.right).elim false (fun tag => decide (tag ≠ .base .int))

theorem checked_typed_nonint_reads_the_actual_supported_head496
    {s : GeneralDeclarativeHead320.State} {t : Table} (att : Attached s t) (site : Nat) :
    checkBackedTypedNonInt496 s t site = true ↔
      ∃ row ∈ (restriction (support att)).equations, GeneralDeclarativeLowerKnown321.Alias (restriction (support att)) site row.left ∧
        ∃ tag, tag ≠ .base .int ∧ exactExpressionHead496 row.right = some tag := by
  rw [checkBackedTypedNonInt496,List.any_eq_true]
  constructor
  · rintro ⟨row,present,used⟩
    obtain ⟨link,read⟩ := Bool.and_eq_true_iff.mp used
    cases code : exactExpressionHead496 row.right with
    | none => simp [code] at read
    | some tag =>
      exact ⟨row,(visible_iff att _).mpr present,(projected_alias_graph_exact496 att _ _).mp link,
        tag,of_decide_eq_true (by simpa only [code,Option.elim_some] using read),code⟩
  · rintro ⟨row,present,link,tag,other,code⟩
    refine ⟨row,(visible_iff att _).mp present,Bool.and_eq_true_iff.mpr
      ⟨(projected_alias_graph_exact496 att _ _).mpr link,?_⟩⟩
    rw [code]
    exact decide_eq_true other

theorem a_backed_exact_expression_head_refutes_literal_int_in_every_model496
    {s : GeneralDeclarativeHead320.State} {t : Table} (att : Attached s t) {site : Nat}
    (found : checkBackedTypedNonInt496 s t site = true) (m : GeneralNominalCommonBridge.Assignment)
    (fits : GeneralDeclarativeHead320.Models s m) : ¬ Subtype (m site).1 (.base .int) := by
  obtain ⟨row,used,link,tag,other,typed⟩ := (checked_typed_nonint_reads_the_actual_supported_head496 att site).mp found
  have projectedFits := restrict_models (support att) m fits
  have same := eqv_trans (GeneralDeclarativeAliasMeaning321.alias_sound link m projectedFits)
    (projectedFits.2 row used)
  have header : Tagged (m site).1 tag := tagged_equivalent same (exact_expression_head_is_semantically_tagged496 typed _ _)
  exact fun below => other (tag_subtype header (tagged_scalar .int) below)

theorem positive_typed_mismatch_excludes_that_original_where_head496
    {p : FullProblem} {a : RawWhereSpan494} {c : RawTailCandidateClaim493} {t : Table}
    (locator : OriginalFieldLocator496 p a c)
    (att : Attached p.old.state.core.current.ordinary t)
    (checked : checkBackedTypedNonInt496 p.old.state.core.current.ordinary t a.field.center = true) :
    ∃ d : Declaration, CandidateTape485.OriginalRosterCell485 p c.index (c.ordinal,d) ∧
      ∀ (m : I72.Model), Fits p.old.state m → ∀ capture,
      ¬ CommonRoleOutermostResolver.All₂ (DeepHead p.old.state.core capture)
        p.old.root.demand.arguments d.head := by
  obtain ⟨args,_,written,d,cell,shape⟩ := locator
  refine ⟨d,cell,?_⟩
  intro m fit capture matched
  rw [args,shape.2.1] at matched
  cases matched with
  | cons one _ =>
    cases one with
    | declared view _ =>
      have bad := view.syntaxHead
      change GeneralDeclarationPatterns.Pattern.record _ _ _ = .app _ _ at bad
      cases bad
    | ordinary original =>
      obtain ⟨_,code,compiled,center⟩ := original
      have expected : translate (authoredRegistry p.old.state.core.current).constructors
          (interpretation p.old.state.core.current.environment.source.snapshot)
          (openHead a.label c.intName c.binder) = some (spanTailCode494 a.label c.binder) := by
        simp [openHead,spanTailCode494,translate,translateMany,shape.2.2.2.2.2.2]
      obtain rfl := Option.some.inj (compiled.symm.trans expected)
      have denotation := GeneralDeclarativeNormalized320.center_sound center m.assignment fit.1.1
      change Equivalent (m.assignment a.root.center).1 (CommonNominalFullCarrier.record a.label (.base .int)
        (m.assignment (capture c.binder).center).1) at denotation
      have store := fit.1.1.2 _ written
      change Equivalent (m.assignment a.root.center).1
        (CommonNominalFullCarrier.record a.label (m.assignment a.field.center).1 (m.assignment a.tail.center).1) at store
      have bridge := eqv_trans ⟨store.2,store.1⟩ denotation
      exact a_backed_exact_expression_head_refutes_literal_int_in_every_model496 att checked m.assignment
        fit.1.1 (GeneralDeclarativeRecordIntervals330.projected_below a.label false
          (GeneralDeclarativeRecordIntervals330.direct ..) (GeneralDeclarativeRecordIntervals330.direct ..) bridge.1)

theorem existing_backed_scalar_mismatch_is_retained_by_the_typed_test496
    {s : GeneralDeclarativeHead320.State} {t : Table} (att : Attached s t) (site : Nat)
    (old : checkBackedScalarConflict496 s t site = true) :
    checkBackedTypedNonInt496 s t site = true := by
  obtain ⟨base,different,row,present,alias,typed⟩ := (check_backed_nonint_exact496 att site).mp old
  have scalar := (zero_scalar_exact496 row base).mpr typed
  have exactShape : exactExpressionHead496 row.right = some (.base base) := by
    rcases row with ⟨owner,exp⟩
    cases exp with
    | primitive code args =>
      cases code <;> cases args <;> simp_all [zeroScalar496,exactExpressionHead496]
    | «variable» | nominal | record | variant | join => simp [zeroScalar496] at scalar
  exact (checked_typed_nonint_reads_the_actual_supported_head496 att site).mpr
    ⟨row,present,alias,.base base,fun equal => different (Head.base.inj equal),exactShape⟩

theorem a_typed_mismatch_does_not_override_a_fitting_original_int_field496
    {p : FullProblem} {a : RawWhereSpan494} {t : Table}
    (att : Attached p.old.state.core.current.ordinary t) (raw : OriginalWhereSpan496 p.old a)
    (m : I72.Model) (fit : Fits p.old.state m) :
    checkBackedTypedNonInt496 p.old.state.core.current.ordinary t a.field.center = false := by
  apply Bool.eq_false_iff.mpr
  intro wrong
  have rawInt : GeneralDeclarativeLowerKnown321.Knows p.old.state.core.current.ordinary
      a.field.center (.primitive (.scalar .int) 0) :=
    GeneralDeclarativeLowerKnown321.knows_row (code := .primitive (.scalar .int) [])
      (raw.2.2.2.2 .actual).2.2 rfl
  have asInt := actual_known_scalar_is_seen_in_every_fit494 rawInt m.assignment fit.1.1
  exact a_backed_exact_expression_head_refutes_literal_int_in_every_model496 att wrong
    m.assignment fit.1.1 asInt.1

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
