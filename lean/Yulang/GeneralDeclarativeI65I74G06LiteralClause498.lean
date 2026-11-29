import Yulang.GeneralDeclarativeI65I74G06OriginalLocation498
import Yulang.GeneralDeclarativeI65I74GeneralWhereSpan496

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeI65 (AuthoredBodyFrame393 frameWhereKids400 children LiteralWhereEntry)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeDemand320 (Bounds WhereArg)
open GeneralDeclarativeSourceEmission322 (Names inputs useArg)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open GeneralDeclarationPatterns (Pattern)
open CommonRoleOutermostResolver (All₂)
open OpenTail414 (checkGeneralWhereBounds496 check_general_where_bounds_exact496)
open RetainedFull445 (FullProblem)

theorem g06_actual_child_keeps_the_literal_original_clause_ordinal498
    {p : FullProblem} (a : G06OriginalSite498 p) :
    a.child = ⟨p.old.root.occurrence ++ [a.clauseIndex],(a.frame.whereFor a.clause).demand⟩ := by
  have h := a.childAt
  simp [frameWhereKids400,children,AuthoredBodyFrame393.clauses,List.getElem?_zipIdx,a.clauseAt] at h
  exact h.symm

theorem a_g06_literal_variable_child_argument_is_the_real_lexical_capture498
    {p : FullProblem} (a : G06OriginalSite498 p) {n : Nat}
    (literal : a.argumentPattern = .var n) :
    a.argument = a.frame.names.input n := by
  have found := a.argumentAt
  rw [g06_actual_child_keeps_the_literal_original_clause_ordinal498 a] at found
  have actual := GeneralDeclarativeSourceEmission322.exact_at a.frame.names
    (a.frame.placement.compound a.clause) 0 a.clause.arguments a.whereArgument a.patternAt
  have eq := Option.some.inj (found.symm.trans actual)
  simpa [useArg, literal,GeneralDeclarationPatterns.normalize] using eq

theorem g06_literal_variable_at_valid_bounds_is_a_where_read498
    (s : GeneralDeclarativeHead320.State) (catalogue : GeneralDeclarationPatterns.Constructors)
    (interpret : GeneralNominalInspection.Interpretation) (capture : Nat → Capture)
    (n : Nat) (bounded : Bounds s (capture n)) :
    WhereArg s catalogue interpret capture (capture n) (.var n) := by
  refine ⟨.variable n,rfl,?_,.capture ?_ ?_,.capture ?_ ?_,.capture ?_ ?_⟩
  · intro name used
    have eq : name = n := by simpa [GeneralNominalExpressionIntervals237.reads] using used
    subst name
    exact bounded
  all_goals exact .refl _

def checkG06LiteralWhereArguments498 (s : GeneralDeclarativeHead320.State)
    (capture : Nat → Capture) (ps : List Pattern) : Bool :=
  ps.all fun p => match p with
  | .var n => checkGeneralWhereBounds496 s (capture n)
  | _ => false

theorem check_g06_literal_where_arguments_exact498 (s : GeneralDeclarativeHead320.State)
    (cap : Nat → Capture) (ps : List Pattern) :
    checkG06LiteralWhereArguments498 s cap ps = true ↔
      ∀ p ∈ ps, ∃ n, p = .var n ∧ Bounds s (cap n) := by
  simp only [checkG06LiteralWhereArguments498,List.all_eq_true]
  constructor
  · intro h p present
    have checked := h p present
    cases p with
    | var n => exact ⟨n,rfl,(check_general_where_bounds_exact496 ..).mp checked⟩
    | app | record | variant | join => contradiction
  · intro h p present
    obtain ⟨n,rfl,yes⟩ := h p present
    exact (check_general_where_bounds_exact496 ..).mpr yes

theorem read_g06_literal_where_arguments_in_original_order498
    (s : GeneralDeclarativeHead320.State) (catalogue : GeneralDeclarationPatterns.Constructors)
    (interpret : GeneralNominalInspection.Interpretation)
    (names : Names) (placement : Nat → Capture) (first : Nat) (ps : List Pattern)
    (read : checkG06LiteralWhereArguments498 s names.input ps = true) :
    All₂ (WhereArg s catalogue interpret names.input) (inputs names placement first ps) ps := by
  have li := (check_g06_literal_where_arguments_exact498 ..).mp read
  clear read
  induction ps generalizing first with
  | nil => exact .nil
  | cons head tail ih =>
    obtain ⟨name,rfl,bounded⟩ := li head List.mem_cons_self
    have tailRead (p : Pattern) (member : p ∈ tail) := li p (List.mem_cons_of_mem _ member)
    exact .cons (g06_literal_variable_at_valid_bounds_is_a_where_read498 s catalogue interpret names.input name bounded)
      (ih (first+1) tailRead)

theorem a_checked_g06_literal_clause_keeps_the_original_child_arguments498
    {p : FullProblem} (a : G06OriginalSite498 p)
    (read : checkG06LiteralWhereArguments498 p.old.state.core.current.ordinary a.frame.names.input a.clause.arguments = true) :
    All₂ (WhereArg p.old.state.core.current.ordinary
      (authoredRegistry p.old.state.core.current).constructors
      (interpretation p.old.state.core.current.environment.source.snapshot) a.frame.names.input)
      a.child.demand.arguments a.clause.arguments := by
  rw [g06_actual_child_keeps_the_literal_original_clause_ordinal498 a]
  exact read_g06_literal_where_arguments_in_original_order498 _ _ _ _ _ 0 _ read

theorem a_literal_where_read_needs_its_own_capture_bounds498
    {s : GeneralDeclarativeHead320.State} {cat interp cap argument n}
    (actual : WhereArg s cat interp cap argument (.var n)) :
    Bounds s (cap n) := by
  obtain ⟨code,compiled,tracks,_,_,_⟩ := actual
  have same : code = .variable n := Option.some.inj (compiled.symm.trans rfl)
  subst code
  exact tracks n (by simp [GeneralNominalExpressionIntervals237.reads])

private theorem a_where_read_list_covers_each_source_pattern498
    {s : GeneralDeclarativeHead320.State} {cat interp cap arguments patterns}
    (all : All₂ (WhereArg s cat interp cap) arguments patterns) :
    ∀ p ∈ patterns, ∃ argument, WhereArg s cat interp cap argument p := by
  induction all with
  | nil =>
    intro _ impossible
    cases impossible
  | @cons argument pattern _ _ head _ ih =>
    intro p somewhere
    rcases List.mem_cons.mp somewhere with rfl|tail
    · exact ⟨argument,head⟩
    · exact ih p tail

theorem original_variable_clause_checker_iff_source_correlated_reads498
    {p : FullProblem} (a : G06OriginalSite498 p)
    (literal : ∀ pat ∈ a.clause.arguments, ∃ name, pat = .var name) :
    checkG06LiteralWhereArguments498 p.old.state.core.current.ordinary a.frame.names.input a.clause.arguments = true ↔
    All₂ (WhereArg p.old.state.core.current.ordinary
      (authoredRegistry p.old.state.core.current).constructors
      (interpretation p.old.state.core.current.environment.source.snapshot) a.frame.names.input)
      a.child.demand.arguments a.clause.arguments := by
  refine ⟨a_checked_g06_literal_clause_keeps_the_original_child_arguments498 a,?_⟩
  intro reads
  apply (check_g06_literal_where_arguments_exact498 ..).mpr
  intro pat present
  obtain ⟨n,rfl⟩ := literal pat present
  obtain ⟨_,actual⟩ := a_where_read_list_covers_each_source_pattern498 reads (.var n) present
  exact ⟨n,rfl,a_literal_where_read_needs_its_own_capture_bounds498 actual⟩

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
