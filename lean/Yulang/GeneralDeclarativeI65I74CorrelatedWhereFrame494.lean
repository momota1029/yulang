import Yulang.GeneralDeclarativeI65I74CorrelatedWhere494

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeI65 (AuthoredBodyFrame393 frameWhereKids400 children Request)
open GeneralDeclarativeEmissionForest322 (Placement)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarations (Declaration)
open RetainedFull445 (FullProblem)
open CandidateTape485 (OriginalRosterCell485)
open GeneralDeclarativeOrigins321 (Supported restriction backed_iff)
open GeneralDeclarativeLowerKnown321 (Tag Knows Ready Delayed knows_mono)
open GeneralDeclarativeWitnessRank350 (rank)
open List410 (ExactEscapeWire checkExactEscape aliasRanks aliasRanks_eq_on_original_alias410
  exact_escape_refutes_raw_root_K2410)
open Checker408 (Problem)

def spanWhereQuery494 (p : FullProblem) (a : RawWhereSpan494) : Request :=
  ⟨p.old.root.occurrence ++ [0],⟨p.old.root.demand.role,[a.tail],[]⟩⟩

def spanTailFrame494 {p : FullProblem} {a : RawWhereSpan494} {c : RawTailCandidateClaim493}
    {d : Declaration} (original : OriginalRosterCell485 p c.index (c.ordinal,d))
    (placement : Placement) : AuthoredBodyFrame393 p.old.state.core p.old.root :=
  ⟨c.ordinal,d,original.2.2,List.mem_of_getElem? original.1,placement,spanTailCapture494 c.binder a.tail⟩

theorem span_frame_where_keeps_the_three_original_names494 {p : FullProblem}
    {a : RawWhereSpan494} {c : RawTailCandidateClaim493} {d : Declaration}
    (original : OriginalRosterCell485 p c.index (c.ordinal,d))
    (shape : TailCandidateLocalShape493 p (a.names .lower) c d) (placement : Placement) :
    let f := spanTailFrame494 original placement (a := a)
    f.decl.requirements[0]? = some (tailRequirement p.old.root.demand.role c.binder c.clause) ∧
    frameWhereKids400 f = [spanWhereQuery494 p a] := by
  let f := spanTailFrame494 original placement (a := a)
  have binds : f.decl.outputBinders = [] := shape.2.2.2.2.1
  have clause : f.decl.requirements = [tailRequirement p.old.root.demand.role c.binder c.clause] :=
    shape.2.2.1
  have name := (writes_do_not_shadow_literal_tail_capture494 f binds c.binder).trans
      (span_tail_capture_is_its_original_triple494 c.binder a.tail)
  change f.decl.requirements[0]? = _ ∧ frameWhereKids400 f = _
  refine ⟨by rw [clause]; rfl,?_⟩
  unfold frameWhereKids400 AuthoredBodyFrame393.clauses
  rw [clause]
  simp [AuthoredBodyFrame393.whereFor,GeneralDeclarativeSourceEmission322.demand,
    GeneralDeclarativeSourceEmission322.inputs,GeneralDeclarativeSourceEmission322.useArg,
    GeneralDeclarationPatterns.normalize,tailRequirement,children,spanWhereQuery494,name]

theorem original_span_where_delayed_iff_lower_unknown494 (p : FullProblem) (a : RawWhereSpan494)
    {s : GeneralDeclarativeHead320.State} {completed : Nat → Prop} (support : Supported s completed) :
    Delayed support (spanWhereQuery494 p a).demand ↔
      ∀ tag, ¬ Knows (restriction support) a.tail.lower tag := by
  unfold Delayed spanWhereQuery494
  constructor
  · rintro ⟨c,got,h⟩
    cases List.mem_singleton.mp got
    exact h
  · intro h
    exact ⟨a.tail,List.mem_cons_self,h⟩

/-- Lower endpoint only: upper/center constructors need not be hidden,
and caller-supplied dependency/placement cannot manufacture a lower read. -/
def checkOriginalCorrelatedIsolatedTail494 (p : FullProblem) (a : RawWhereSpan494)
    (c : RawTailCandidateClaim493) (w : ExactEscapeWire) : Bool :=
  checkOriginalRawWhereSpan494 p.old a &&
    (checkOriginalRosterTailCandidate493 p (a.names .lower) c &&
      (checkExactEscape p.old.state.core.current.ordinary a.root.lower w &&
       checkRawTailAliasRankSeparated493 p.old ⟨a.origins.lower,w⟩ (a.names .lower)))

theorem check_original_correlated_isolated_tail_exact494 (p : FullProblem) (a : RawWhereSpan494)
    (c : RawTailCandidateClaim493) (w : ExactEscapeWire) :
    checkOriginalCorrelatedIsolatedTail494 p a c w = true ↔
      OriginalRawWhereSpan494 p.old a ∧ OriginalRosterTailCandidate493 p (a.names .lower) c ∧
      checkExactEscape p.old.state.core.current.ordinary a.root.lower w = true ∧
      RawTailAliasRankSeparated493 p.old ⟨a.origins.lower,w⟩ (a.names .lower) := by
  simp only [checkOriginalCorrelatedIsolatedTail494,Bool.and_eq_true,
    check_original_raw_where_span_exact494,checkOriginalRosterTailCandidate493_exact,
    checkRawTailAliasRankSeparated493_exact]

theorem checked_span_tail_has_no_available_lower_constructor494 {p : FullProblem}
    {a : RawWhereSpan494} {c : RawTailCandidateClaim493} {w : ExactEscapeWire}
    (checked : checkOriginalCorrelatedIsolatedTail494 p a c w = true)
    {completed : Nat → Prop} (support : Supported p.old.state.core.current.ordinary completed)
    (tag : Tag) : ¬ Knows (restriction support) a.tail.lower tag := by
  obtain ⟨_,_,escape,noRows,_⟩ := (check_original_correlated_isolated_tail_exact494 p a c w).mp checked
  have good : aliasRanks p.old.state.core.current.ordinary (rank w.ranks) = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp escape).1).1
  have sub : (restriction support).equations ⊆ p.old.state.core.current.ordinary.equations := by
    intro row atRow
    obtain ⟨origin,back,_⟩ := (backed_iff support row).mp atRow
    exact support.ordinary back
  intro visible
  obtain ⟨e,present,alias,_⟩ :=
    knows_mono (s := restriction support) (t := p.old.state.core.current.ordinary) rfl sub visible
  exact noRows e present (aliasRanks_eq_on_original_alias410 good alias).symm

theorem checked_span_tail_has_no_root_K2494 {p : FullProblem} {a : RawWhereSpan494}
    {c : RawTailCandidateClaim493} {w : ExactEscapeWire}
    (checked : checkOriginalCorrelatedIsolatedTail494 p a c w = true) :
    ¬ RootCycle p.old.state p.old.root := by
  obtain ⟨raw,_,escape,_⟩ := (check_original_correlated_isolated_tail_exact494 p a c w).mp checked
  rintro ⟨arg,inDemand,cycle⟩
  rw [raw.1] at inDemand
  cases List.mem_singleton.mp inDemand
  exact exact_escape_refutes_raw_root_K2410 escape cycle

/-- The original rows and the real authored spelling determine a
three-name potential where input; the projected lower is still unknown.
It is not an elected/issued child or a complete G06 report. -/
theorem checked_correlated_where_frame_keeps_inputs_and_delays494
    {p : FullProblem} {a : RawWhereSpan494} {c : RawTailCandidateClaim493} {w : ExactEscapeWire}
    (checked : checkOriginalCorrelatedIsolatedTail494 p a c w = true) (placement : Placement)
    {completed : Nat → Prop} (support : Supported p.old.state.core.current.ordinary completed) :
    ∃ f : AuthoredBodyFrame393 p.old.state.core p.old.root,
      OriginalRosterCell485 p c.index (c.ordinal,f.decl) ∧ f.ordinal = c.ordinal ∧
      f.input = spanTailCapture494 c.binder a.tail ∧
      CommonRoleOutermostResolver.All₂
        (GeneralDeclarativeI65.DeepHead p.old.state.core f.input)
        p.old.root.demand.arguments f.decl.head ∧
      f.decl.requirements[0]? = some (tailRequirement p.old.root.demand.role c.binder c.clause) ∧
      frameWhereKids400 f = [spanWhereQuery494 p a] ∧ Delayed support (spanWhereQuery494 p a).demand := by
  obtain ⟨raw,⟨decl,cell,shape⟩,_,_⟩ :=
    (check_original_correlated_isolated_tail_exact494 p a c w).mp checked
  have both := span_frame_where_keeps_the_three_original_names494 cell shape placement
  exact ⟨spanTailFrame494 cell placement,cell,rfl,rfl,
    span_tail_head_at_actual_center494 raw shape,both.1,both.2,
    (original_span_where_delayed_iff_lower_unknown494 p a support).mpr
      (checked_span_tail_has_no_available_lower_constructor494 checked support)⟩

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
