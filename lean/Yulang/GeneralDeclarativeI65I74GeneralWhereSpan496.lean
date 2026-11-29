import Yulang.GeneralDeclarativeI65I74CorrelatedWhere494
import Yulang.GeneralDeclarativeI65I74ProjectedAliasClosure496

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeHead320 (byMode Read)
open GeneralDeclarativeBounds319 (Bound)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeDemand320 (Bounds WhereArg WhereMeaning where_arg)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralNominalCenteredHeadMatExpressions (translate translateMany)
open GeneralNominalMaterialization (Mode)
open GeneralSourceMetadataRows291 (interpretation)
open RetainedFull445 (FullProblem)
open GeneralDeclarations (Declaration)
open Checker408 (Problem)

def checkDirectBound496 (s : GeneralDeclarativeHead320.State) (a b : Nat) : Bool :=
  decide (a = b) || directedBoundGraph496 s a b

theorem check_direct_bound_bool_exact496 (s : GeneralDeclarativeHead320.State) (a b : Nat) :
    checkDirectBound496 s a b = true ↔ Bound s.normal a b := by
  simpa only [checkDirectBound496,Bool.or_eq_true,decide_eq_true_eq] using
    check_directed_bound_exact496 s a b

def checkGeneralWhereBounds496 (s : GeneralDeclarativeHead320.State) (a : Capture) : Bool :=
  checkDirectBound496 s a.lower a.center && checkDirectBound496 s a.center a.upper

theorem check_general_where_bounds_exact496 (s : GeneralDeclarativeHead320.State) (a : Capture) :
    checkGeneralWhereBounds496 s a = true ↔ Bounds s a := by
  simp only [checkGeneralWhereBounds496,Bool.and_eq_true,check_direct_bound_bool_exact496,Bounds]

def OriginalWhereSpan496 (p : Problem) (a : RawWhereSpan494) : Prop :=
  p.root.demand.arguments = [a.root] ∧ p.root.demand.outputs = [] ∧
  Bounds p.state.core.current.ordinary a.root ∧ Bounds p.state.core.current.ordinary a.tail ∧
  ∀ mode, a.atMode p mode

def checkOriginalWhereSpan496 (p : Problem) (a : RawWhereSpan494) : Bool :=
  let s := p.state.core.current.ordinary
  originalWhereSpanArg494 p a.root &&
    (p.root.demand.outputs.isEmpty &&
     (checkGeneralWhereBounds496 s a.root && (checkGeneralWhereBounds496 s a.tail &&
       (a.checkAt p .lower && (a.checkAt p .actual && a.checkAt p .upper)))))

theorem check_original_where_span_exact496 (p : Problem) (a : RawWhereSpan494) :
    checkOriginalWhereSpan496 p a = true ↔ OriginalWhereSpan496 p a := by
  simp only [checkOriginalWhereSpan496,OriginalWhereSpan496,Bool.and_eq_true,
    original_where_span_argument_exact494,List.isEmpty_iff,check_general_where_bounds_exact496,
    check_where_span_mode_exact494]
  constructor
  · rintro ⟨arg,out,root,tail,l,m,u⟩
    exact ⟨arg,out,root,tail,fun mode => by cases mode with | lower => exact l | upper => exact u | actual => exact m⟩
  · rintro ⟨arg,out,root,tail,all⟩
    exact ⟨arg,out,root,tail,all .lower,all .actual,all .upper⟩

theorem original_explicit_range_is_still_a_valid_span496 {p : Problem} {a : RawWhereSpan494}
    (legacy : OriginalRawWhereSpan494 p a) : OriginalWhereSpan496 p a :=
  ⟨legacy.1,legacy.2.1,RepeatedCenters421.exact_range_bounds421 legacy.2.2.1,
    RepeatedCenters421.exact_range_bounds421 legacy.2.2.2.1,legacy.2.2.2.2⟩

theorem original_where_span_reads_every_retained_mode496 {p : Problem} {a : RawWhereSpan494}
    (raw : OriginalWhereSpan496 p a) (binder : Nat) (mode : Mode) :
    Read p.state.core.current.ordinary (spanTailCapture494 binder a.tail) mode
      (byMode a.root mode) (spanTailCode494 a.label binder) := by
  obtain ⟨_,row,integer⟩ := raw.2.2.2.2 mode
  refine .record row (.primitive (n := 0) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    integer (fun i => Fin.elim0 i)) (.capture ?_ ?_)
  all_goals rw [span_tail_capture_is_its_original_triple494]; exact .refl _

theorem retained_mode_span_matches_the_actual_candidate496 {p : FullProblem} {a : RawWhereSpan494}
    {c : RawTailCandidateClaim493} {d : Declaration} (raw : OriginalWhereSpan496 p.old a)
    (shape : TailCandidateLocalShape493 p (a.names .lower) c d) :
    CommonRoleOutermostResolver.All₂ (GeneralDeclarativeI65.DeepHead p.old.state.core
      (spanTailCapture494 c.binder a.tail)) p.old.root.demand.arguments d.head := by
  rw [raw.1,shape.2.1]
  have compiled : translate (authoredRegistry p.old.state.core.current).constructors
      (interpretation p.old.state.core.current.environment.source.snapshot)
      (openHead a.label c.intName c.binder) = some (spanTailCode494 a.label c.binder) := by
    simp [openHead,spanTailCode494,translate,translateMany,shape.2.2.2.2.2.2]
  exact .cons (.ordinary ⟨raw.2.2.1,_,compiled,
    .direct (.structural (original_where_span_reads_every_retained_mode496 raw c.binder .actual))⟩) .nil

theorem retained_span_where_uses_actual_bounds_and_original_capture496 {p : Problem} {a : RawWhereSpan494}
    (raw : OriginalWhereSpan496 p a) (binder : Nat) :
    WhereArg p.state.core.current.ordinary (authoredRegistry p.state.core.current).constructors
      (interpretation p.state.core.current.environment.source.snapshot)
      (spanTailCapture494 binder a.tail) a.tail (.var binder) := by
  refine ⟨.variable binder,rfl,?_,.capture ?_ ?_,.capture ?_ ?_,.capture ?_ ?_⟩
  · intro name used
    have h : name = binder := by simpa [GeneralNominalExpressionIntervals237.reads] using used
    subst name
    rw [span_tail_capture_is_its_original_triple494]
    exact raw.2.2.2.1
  all_goals rw [span_tail_capture_is_its_original_triple494]; exact .refl _

theorem retained_span_correlates_the_same_model_in_all_modes496 {p : Problem} {a : RawWhereSpan494}
    (raw : OriginalWhereSpan496 p a) (binder : Nat) (m : I72.Model) (fit : Fits p.state m) :
    (∀ mode, CommonNominalFullCarrier.Equivalent (m.assignment (byMode a.root mode)).1
      (CommonNominalFullCarrier.record a.label (.base .int) (m.assignment (byMode a.tail mode)).1)) ∧
    WhereMeaning (authoredRegistry p.state.core.current).constructors
      (interpretation p.state.core.current.environment.source.snapshot)
      (spanTailCapture494 binder a.tail) m.assignment a.tail (.var binder) := by
  refine ⟨fun mode => ?_,where_arg (retained_span_where_uses_actual_bounds_and_original_capture496 raw binder)
    m.assignment fit.1.1⟩
  have semantic := GeneralDeclarativeHead320.read_sound
    (original_where_span_reads_every_retained_mode496 raw binder mode) m.assignment fit.1.1
  simpa [spanTailCode494,GeneralNominalCenteredHeadMatExpressions.value,
    GeneralNominalCenteredHeadMatExpressions.values,GeneralNominalCenteredHeadMatExpressions.primitiveValue,
    GeneralDeclarativeHead320.variables_eq,span_tail_capture_is_its_original_triple494] using semantic

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
