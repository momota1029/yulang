import Yulang.GeneralDeclarativeI65I74G06VariableFieldRecord498

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open RetainedFull445 (FullProblem)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeDemand320 (WhereArg Bounds)
open GeneralDeclarativeHead320 (Read byMode)
open GeneralDeclarativeSourceEmission322 (Names useArg inputs)
open GeneralNominalMaterialization (Mode)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open CommonRoleOutermostResolver (All₂)
open OpenTail414 (openRow checkGeneralWhereBounds496 check_general_where_bounds_exact496)

def checkG06CompoundMode498 (s : GeneralDeclarativeHead320.State) (capture : Nat → Capture)
    (arg : Capture) (label field tail : Nat) (mode : Mode) : Bool :=
  decide (openRow (byMode arg mode) label (byMode (capture field) mode) (byMode (capture tail) mode) ∈
    s.equations)

def checkG06CompoundRecordArg498 (s : GeneralDeclarativeHead320.State) (capture : Nat → Capture)
    (arg : Capture) (label field tail : Nat) : Bool :=
  checkGeneralWhereBounds496 s (capture field) && (checkGeneralWhereBounds496 s (capture tail) &&
    (checkG06CompoundMode498 s capture arg label field tail .lower &&
    (checkG06CompoundMode498 s capture arg label field tail .actual &&
      checkG06CompoundMode498 s capture arg label field tail .upper)))

theorem g06_compound_record_where_reads_all_actual_modes498
    (s : GeneralDeclarativeHead320.State) (cat : GeneralDeclarationPatterns.Constructors)
    (interp : GeneralNominalInspection.Interpretation) (capture : Nat → Capture)
    (arg : Capture) (label field tail : Nat)
    (valid : checkG06CompoundRecordArg498 s capture arg label field tail = true) :
    WhereArg s cat interp capture arg (.record label (.var field) (.var tail)) := by
  simp only [checkG06CompoundRecordArg498,checkG06CompoundMode498,Bool.and_eq_true,
    check_general_where_bounds_exact496,decide_eq_true_eq] at valid
  obtain ⟨fieldBounds,tailBounds,lo,ce,hi⟩ := valid
  have read (mode : Mode) :
      Read s capture mode (byMode arg mode) (g06VariableRecordCode498 label field tail) := by
    apply Read.record (l := byMode (capture field) mode) (r := byMode (capture tail) mode)
    · cases mode <;> first | exact lo | exact ce | exact hi
    · exact .capture (.refl _) (.refl _)
    · exact .capture (.refl _) (.refl _)
  refine ⟨g06VariableRecordCode498 label field tail,rfl,?_,read .lower,read .actual,read .upper⟩
  intro n seen
  simp [g06VariableRecordCode498,GeneralNominalExpressionIntervals237.reads] at seen
  rcases seen with rfl|rfl
  · exact fieldBounds
  · exact tailBounds

def checkG06SimpleWhereArg498 (s : GeneralDeclarativeHead320.State) (names : Names)
    (placement : Capture) (pattern : Pattern) : Bool :=
  match pattern with
  | .var n => checkGeneralWhereBounds496 s (names.input n)
  | .record label (.var field) (.var tail) =>
      checkG06CompoundRecordArg498 s names.input (useArg names placement pattern) label field tail
  | _ => false

theorem g06_simple_where_arg_returns_the_real_placed_argument498
    (s : GeneralDeclarativeHead320.State) (cat : GeneralDeclarationPatterns.Constructors)
    (interp : GeneralNominalInspection.Interpretation) (names : Names)
    (placement : Capture) (pattern : Pattern)
    (valid : checkG06SimpleWhereArg498 s names placement pattern = true) :
    WhereArg s cat interp names.input (useArg names placement pattern) pattern := by
  cases pattern with
  | var n =>
    exact g06_literal_variable_at_valid_bounds_is_a_where_read498 s cat interp names.input n
      ((check_general_where_bounds_exact496 ..).mp valid)
  | record label f t =>
    cases f <;> cases t <;>
      first | contradiction | exact g06_compound_record_where_reads_all_actual_modes498 s cat interp names.input _ _ _ _ valid
  | app | variant | join => contradiction

def checkG06SimpleWhereInputs498 (s : GeneralDeclarativeHead320.State) (names : Names)
    (placement : Nat → Capture) (idx : Nat) : List Pattern → Bool
  | [] => true
  | pat :: ps => checkG06SimpleWhereArg498 s names (placement idx) pat &&
      checkG06SimpleWhereInputs498 s names placement (idx+1) ps

theorem g06_mixed_original_where_inputs_are_correlated498
    (s : GeneralDeclarativeHead320.State) (cat : GeneralDeclarationPatterns.Constructors)
    (interp : GeneralNominalInspection.Interpretation) (names : Names)
    (placement : Nat → Capture) (idx : Nat) (original : List Pattern)
    (valid : checkG06SimpleWhereInputs498 s names placement idx original = true) :
    All₂ (WhereArg s cat interp names.input) (inputs names placement idx original) original := by
  induction original generalizing idx with
  | nil => exact .nil
  | cons pat later ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp valid
    exact .cons (g06_simple_where_arg_returns_the_real_placed_argument498 s cat interp names _ pat first)
      (ih (idx+1) rest)

def checkG06OriginalSimpleClause498 {p : FullProblem} (a : G06OriginalSite498 p) : Bool :=
  checkG06SimpleWhereInputs498 p.old.state.core.current.ordinary a.frame.names
    (a.frame.placement.compound a.clause) 0 a.clause.arguments

theorem checked_g06_mixed_original_clause_retains_every_where_input498
    {p : FullProblem} (a : G06OriginalSite498 p) (checked : checkG06OriginalSimpleClause498 a = true) :
    All₂ (WhereArg p.old.state.core.current.ordinary
      (authoredRegistry p.old.state.core.current).constructors
      (interpretation p.old.state.core.current.environment.source.snapshot) a.frame.names.input)
      a.child.demand.arguments a.clause.arguments := by
  rw [g06_actual_child_keeps_the_literal_original_clause_ordinal498 a]
  exact g06_mixed_original_where_inputs_are_correlated498 _ _ _ _ _ 0 _ checked

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
