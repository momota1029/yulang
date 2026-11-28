import Yulang.GeneralDeclarativeI65I74CorrelatedWhereFrame494
import Yulang.GeneralDictionaryInspectionHeads215
import Yulang.GeneralDeclarativeRecordIntervals330

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeI65 (SourceHead DeepHead)
open CommonNominalFullCarrier (Ty Equivalent record Subtype)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_trans)
open GeneralNominalCenteredHeadMatExpressions (Expr translate translateMany)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open GeneralDeclarativeLowerKnown321 (Knows constructorTag)
open GeneralDeclarativeOrigins321 (Supported restriction restrict_models)
open GeneralDictionaryInspectionHeads215 (tagged_scalar tagged_equivalent tag_subtype)
open GeneralDeclarativeRecordIntervals330 (direct projected_below)
open RetainedFull445 (FullProblem)
open GeneralDeclarations (Declaration)

/-- Knowing the exact zero-arity scalar at the recorded logical location
is meaningful even when that row is available through a supported alias. -/
theorem actual_known_scalar_is_seen_in_every_fit494
    {s : GeneralDeclarativeHead320.State} {slot : Nat} {base : Inference.Base}
    (known : Knows s slot (.primitive (.scalar base) 0))
    (m : GeneralNominalCommonBridge.Assignment) (fit : GeneralDeclarativeHead320.Models s m) :
    Equivalent (m slot).1 (.base base) := by
  obtain ⟨row,atRow,alias,code⟩ := known
  have fromAlias := GeneralDeclarativeAliasMeaning321.alias_sound alias m fit
  have seen := fit.2 row atRow
  have asScalar : row.right = .primitive (.scalar base) [] := by
    cases h : row.right <;> simp_all [constructorTag]
  simp only [asScalar,GeneralNominalCenteredHeadMatExpressions.value,
    GeneralNominalCenteredHeadMatExpressions.values,GeneralNominalCenteredHeadMatExpressions.primitiveValue]
    at seen
  exact eqv_trans fromAlias seen

/-- Distinct scalar tags cannot be accepted as the literal int field,
not merely because reading an unrelated or unknown site failed. -/
theorem different_known_scalar_cannot_be_the_int_field494
    {s : GeneralDeclarativeHead320.State} {completed : Nat → Prop}
    (support : Supported s completed) {slot : Nat} {base : Inference.Base}
    (different : base ≠ .int) (known : Knows (restriction support) slot (.primitive (.scalar base) 0))
    (m : GeneralNominalCommonBridge.Assignment) (fit : GeneralDeclarativeHead320.Models s m) :
    ¬ Subtype (m slot).1 (.base .int) := by
  have fromRow := actual_known_scalar_is_seen_in_every_fit494 known m (restrict_models support m fit)
  intro wrong
  have eq := tag_subtype (tagged_equivalent fromRow (tagged_scalar base)) (tagged_scalar .int) wrong
  exact different (by cases eq; rfl)

/-- Here the actual center's original record row is retained, but *its
field* is positively known as a distinct scalar. No residual type or
tail-readiness assumption is needed to rule out this named head. -/
theorem actual_opposite_open_field_excludes_its_named_head494 {p : FullProblem}
    {a : RawWhereSpan494} {c : RawTailCandidateClaim493} {d : Declaration}
    (arg : p.old.root.demand.arguments = [a.root])
    (shape : TailCandidateLocalShape493 p (a.names .lower) c d)
    (written : openRow a.root.center a.label a.field.center a.tail.center ∈
      p.old.state.core.current.ordinary.equations)
    {completed : Nat → Prop} (support : Supported p.old.state.core.current.ordinary completed)
    {base : Inference.Base} (different : base ≠ .int)
    (known : Knows (restriction support) a.field.center (.primitive (.scalar base) 0))
    (m : GeneralDeclarativeI65.I72.Model) (fit : Fits p.old.state m) :
    ∀ capture : Nat → Capture, ¬ CommonRoleOutermostResolver.All₂
      (DeepHead p.old.state.core capture) p.old.root.demand.arguments d.head := by
  intro capture ordered
  rw [arg,shape.2.1] at ordered
  cases ordered with
  | cons one _ =>
    cases one with
    | declared view _ =>
      have mismatch := view.syntaxHead
      change GeneralDeclarationPatterns.Pattern.record _ _ _ = .app _ _ at mismatch
      cases mismatch
    | ordinary source =>
      obtain ⟨_,code,compiled,center⟩ := source
      have expected : translate (authoredRegistry p.old.state.core.current).constructors
          (interpretation p.old.state.core.current.environment.source.snapshot)
          (openHead a.label c.intName c.binder) =
          some (spanTailCode494 a.label c.binder) := by
        simp [openHead,spanTailCode494,translate,translateMany,shape.2.2.2.2.2.2]
      have exactCode : code = spanTailCode494 a.label c.binder :=
        Option.some.inj (compiled.symm.trans expected)
      subst code
      have sem := GeneralDeclarativeNormalized320.center_sound center m.assignment fit.1.1
      change Equivalent (m.assignment a.root.center).1 (record a.label (.base .int)
        (m.assignment (capture c.binder).center).1) at sem
      have stored := fit.1.1.2 _ written
      change Equivalent (m.assignment a.root.center).1
        (record a.label (m.assignment a.field.center).1 (m.assignment a.tail.center).1) at stored
      have bridge := eqv_trans ⟨stored.2,stored.1⟩ sem
      exact different_known_scalar_cannot_be_the_int_field494 support different known m.assignment fit.1.1
        (projected_below a.label false (direct ..) (direct ..) bridge.1)

theorem a_checked_span_and_a_distinct_known_center_scalar_cannot_share_a_model494
    {p : FullProblem} {a : RawWhereSpan494} {c : RawTailCandidateClaim493} {w}
    (checked : checkOriginalCorrelatedIsolatedTail494 p a c w = true)
    {completed : Nat → Prop} (support : Supported p.old.state.core.current.ordinary completed)
    {base : Inference.Base} (different : base ≠ .int)
    (known : Knows (restriction support) a.field.center (.primitive (.scalar base) 0))
    (m : GeneralDeclarativeI65.I72.Model) : ¬ Fits p.old.state m := by
  intro fit
  obtain ⟨raw,⟨d,_,shape⟩,_,_⟩ :=
    (check_original_correlated_isolated_tail_exact494 p a c w).mp checked
  exact actual_opposite_open_field_excludes_its_named_head494 raw.1 shape (raw.2.2.2.2 .actual).2.1
    support different known m fit (spanTailCapture494 c.binder a.tail)
    (span_tail_head_at_actual_center494 raw shape)

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
