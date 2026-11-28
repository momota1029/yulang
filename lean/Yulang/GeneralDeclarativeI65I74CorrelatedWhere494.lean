import Yulang.GeneralDeclarativeI65I74OriginalWhereSpan494

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeI65 (AuthoredBodyFrame393 LiteralWhereEntry frameWhereKids400 children)
open GeneralDeclarativeHead320 (byMode Read)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeDemand320 (Bounds WhereArg WhereMeaning where_arg)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry point)
open GeneralNominalCenteredHeadMatExpressions (Expr translate translateMany)
open GeneralNominalMaterialization (Mode)
open GeneralSourceMetadataRows291 (interpretation)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeEmissionForest322 (Placement)
open GeneralDeclarativeBounds319 (Tracks)
open RetainedFull445 (FullProblem)
open CandidateTape485 (OriginalRosterCell485)
open Checker408 (Problem)

def spanTailCapture494 (binder : Nat) (tail : Capture) (name : Nat) : Capture :=
  if name = binder then tail else point 0

theorem span_tail_capture_is_its_original_triple494 (binder : Nat) (tail : Capture) :
    spanTailCapture494 binder tail binder = tail := by simp [spanTailCapture494]

def spanTailCode494 (label binder : Nat) : Expr :=
  .record label (.primitive (.scalar .int) []) (.variable binder)

/-- Every root position is read from its own actual authored record
and its actual integer field; the three modes share one capture map. -/
theorem span_tail_reads_its_original_record_at_every_polarity494 {p : Problem} {a : RawWhereSpan494}
    (raw : OriginalRawWhereSpan494 p a) (binder : Nat) (mode : Mode) :
    Read p.state.core.current.ordinary (spanTailCapture494 binder a.tail) mode
      (byMode a.root mode) (spanTailCode494 a.label binder) := by
  obtain ⟨_,row,integer⟩ := raw.2.2.2.2 mode
  refine .record row
    (.primitive (n := 0) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      integer (fun i => Fin.elim0 i)) (.capture ?_ ?_)
  · rw [span_tail_capture_is_its_original_triple494]; exact .refl _
  · rw [span_tail_capture_is_its_original_triple494]; exact .refl _

theorem span_tail_head_at_actual_center494 {p : FullProblem} {a : RawWhereSpan494}
    {c : RawTailCandidateClaim493} {d : Declaration} (raw : OriginalRawWhereSpan494 p.old a)
    (shape : TailCandidateLocalShape493 p (a.names .lower) c d) :
    CommonRoleOutermostResolver.All₂
      (GeneralDeclarativeI65.DeepHead p.old.state.core (spanTailCapture494 c.binder a.tail))
      p.old.root.demand.arguments d.head := by
  rw [raw.1,shape.2.1]
  have compiled : translate (authoredRegistry p.old.state.core.current).constructors
      (interpretation p.old.state.core.current.environment.source.snapshot)
      (openHead a.label c.intName c.binder) = some (spanTailCode494 a.label c.binder) := by
    simp [openHead,spanTailCode494,translate,translateMany,shape.2.2.2.2.2.2]
  exact .cons (.ordinary ⟨RepeatedCenters421.exact_range_bounds421 raw.2.2.1,
    _,compiled,.direct (.structural (span_tail_reads_its_original_record_at_every_polarity494
      raw c.binder .actual))⟩) .nil

theorem span_tail_where_variable_at_all_polarities494 {p : Problem} {a : RawWhereSpan494}
    (raw : OriginalRawWhereSpan494 p a) (binder : Nat) :
    WhereArg p.state.core.current.ordinary (authoredRegistry p.state.core.current).constructors
      (interpretation p.state.core.current.environment.source.snapshot)
      (spanTailCapture494 binder a.tail) a.tail (.var binder) := by
  refine ⟨.variable binder,rfl,?_,.capture ?_ ?_,.capture ?_ ?_,.capture ?_ ?_⟩
  · intro name used
    have h : name = binder := by simpa [GeneralNominalExpressionIntervals237.reads] using used
    subst name
    rw [span_tail_capture_is_its_original_triple494]
    exact RepeatedCenters421.exact_range_bounds421 raw.2.2.2.1
  all_goals rw [span_tail_capture_is_its_original_triple494]; exact .refl _

/-- One assignment interprets the parent record and its literal child
at all three correlated modes. No common equality of different
positions is assumed or concluded. -/
theorem original_where_span_is_correlated_in_the_same_model494 {p : Problem} {a : RawWhereSpan494}
    (raw : OriginalRawWhereSpan494 p a) (binder : Nat) (m : GeneralDeclarativeI65.I72.Model)
    (fit : Fits p.state m) :
    (∀ mode, CommonNominalFullCarrier.Equivalent (m.assignment (byMode a.root mode)).1
      (CommonNominalFullCarrier.record a.label (.base .int)
        (m.assignment (byMode a.tail mode)).1)) ∧
    WhereMeaning (authoredRegistry p.state.core.current).constructors
      (interpretation p.state.core.current.environment.source.snapshot)
      (spanTailCapture494 binder a.tail) m.assignment a.tail (.var binder) := by
  refine ⟨fun mode => ?_,where_arg (span_tail_where_variable_at_all_polarities494 raw binder)
    m.assignment fit.1.1⟩
  have semantic := GeneralDeclarativeHead320.read_sound
    (span_tail_reads_its_original_record_at_every_polarity494 raw binder mode) m.assignment fit.1.1
  simpa [spanTailCode494,GeneralNominalCenteredHeadMatExpressions.value,
    GeneralNominalCenteredHeadMatExpressions.values,GeneralNominalCenteredHeadMatExpressions.primitiveValue,
    GeneralDeclarativeHead320.variables_eq,
    span_tail_capture_is_its_original_triple494] using semantic

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
