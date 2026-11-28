import Yulang.GeneralDeclarativeI65I74G06LiteralClause498
import Yulang.GeneralDeclarativeI65I74G06ProjectedMeaning498

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open RetainedFull445 (FullProblem)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeHead320 (Read byMode)
open GeneralDeclarativeDemand320 (Bounds)
open GeneralNominalMaterialization (Mode)
open GeneralNominalCenteredHeadMatExpressions (Expr translate)
open GeneralDeclarativeI65 (DeepHead)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open CommonRoleOutermostResolver (All₂)
open CommonNominalFullCarrier (Equivalent record)
open OpenTail414 (openRow originalWhereSpanArg494 original_where_span_argument_exact494
  checkGeneralWhereBounds496 check_general_where_bounds_exact496)

structure G06VariableRecordHint498 where
  root : Capture
  label : Nat
  fieldBinder : Nat

def g06VariableRecordPattern498 (l field tail : Nat) : Pattern := .record l (.var field) (.var tail)
def g06VariableRecordCode498 (l field tail : Nat) : Expr :=
  .record l (.variable field) (.variable tail)

def G06VariableRecordModeRow498 {p : FullProblem} (a : G06OriginalSite498 p)
    (h : G06VariableRecordHint498) (mode : Mode) : Prop :=
  openRow (byMode h.root mode) h.label (byMode (a.frame.input h.fieldBinder) mode)
    (byMode (a.frame.input a.binder) mode) ∈ p.old.state.core.current.ordinary.equations

def checkG06VariableModeRow498 {p : FullProblem} (a : G06OriginalSite498 p)
    (h : G06VariableRecordHint498) (mode : Mode) : Bool :=
  decide (openRow (byMode h.root mode) h.label (byMode (a.frame.input h.fieldBinder) mode)
    (byMode (a.frame.input a.binder) mode) ∈ p.old.state.core.current.ordinary.equations)

def G06VariableRecordHead498 {p : FullProblem} (a : G06OriginalSite498 p)
    (h : G06VariableRecordHint498) : Prop :=
  p.old.root.demand.arguments = [h.root] ∧
  a.frame.decl.head = [g06VariableRecordPattern498 h.label h.fieldBinder a.binder] ∧
  Bounds p.old.state.core.current.ordinary h.root ∧ ∀ mode, G06VariableRecordModeRow498 a h mode

def checkG06VariableRecordHead498 {p : FullProblem} (a : G06OriginalSite498 p)
    (h : G06VariableRecordHint498) : Bool :=
  originalWhereSpanArg494 p.old h.root &&
  (decide (a.frame.decl.head = [g06VariableRecordPattern498 h.label h.fieldBinder a.binder]) &&
  (checkGeneralWhereBounds496 p.old.state.core.current.ordinary h.root &&
   (checkG06VariableModeRow498 a h .lower &&
    (checkG06VariableModeRow498 a h .actual && checkG06VariableModeRow498 a h .upper))))

theorem g06_variable_record_head_checks_all_three_original_rows498
    {p : FullProblem} (a : G06OriginalSite498 p) (h : G06VariableRecordHint498) :
    checkG06VariableRecordHead498 a h = true ↔ G06VariableRecordHead498 a h := by
  simp only [checkG06VariableRecordHead498,G06VariableRecordHead498,
    original_where_span_argument_exact494,Bool.and_eq_true,decide_eq_true_eq,
    check_general_where_bounds_exact496,checkG06VariableModeRow498,G06VariableRecordModeRow498]
  constructor
  · rintro ⟨args,shape,bounds,lo,ce,hi⟩
    exact ⟨args,shape,bounds,fun mode => by cases mode <;> first | exact lo | exact ce | exact hi⟩
  · rintro ⟨args,shape,bounds,all⟩
    exact ⟨args,shape,bounds,all .lower,all .actual,all .upper⟩

theorem g06_variable_modes_read_the_actual_same_captures498
    {p : FullProblem} {a : G06OriginalSite498 p} {h : G06VariableRecordHint498}
    (checked : G06VariableRecordHead498 a h) (mode : Mode) :
    Read p.old.state.core.current.ordinary a.frame.input mode (byMode h.root mode)
      (g06VariableRecordCode498 h.label h.fieldBinder a.binder) :=
  .record (checked.2.2.2 mode) (.capture (.refl _) (.refl _)) (.capture (.refl _) (.refl _))

theorem g06_variable_record_checked_original_head_constructs_deep_head498
    {p : FullProblem} {a : G06OriginalSite498 p} {h : G06VariableRecordHint498}
    (checked : G06VariableRecordHead498 a h) :
    All₂ (DeepHead p.old.state.core a.frame.input) p.old.root.demand.arguments a.frame.decl.head := by
  rw [checked.1,checked.2.1]
  exact .cons (.ordinary ⟨checked.2.2.1,_,rfl,
    .direct (.structural (g06_variable_modes_read_the_actual_same_captures498 checked .actual))⟩) .nil

theorem g06_variable_record_modes_have_same_model_record_meaning498
    {p : FullProblem} {a : G06OriginalSite498 p} {h : G06VariableRecordHint498}
    (checked : G06VariableRecordHead498 a h) (m : I72.Model) (fit : Fits p.old.state m)
    (mode : Mode) :
    Equivalent (m.assignment (byMode h.root mode)).1
      (record h.label (m.assignment (byMode (a.frame.input h.fieldBinder) mode)).1
        (m.assignment (byMode (a.frame.input a.binder) mode)).1) := by
  have result := GeneralDeclarativeHead320.read_sound
    (g06_variable_modes_read_the_actual_same_captures498 checked mode) m.assignment fit.1.1
  simpa [g06VariableRecordCode498,GeneralNominalCenteredHeadMatExpressions.value,
    GeneralDeclarativeHead320.variables_eq] using result

private theorem g06_capture_key_injective498 {a b : Capture} (key : captureKey498 a = captureKey498 b) :
    a = b := by
  rcases a with ⟨al,ac,au⟩
  rcases b with ⟨bl,bc,bu⟩
  simp [captureKey498] at key
  obtain ⟨rfl,rfl,rfl⟩ := key
  rfl

def checkG06VariableRecordBody498 {p : FullProblem} (a : G06OriginalSite498 p)
    (h : G06VariableRecordHint498) : Bool :=
  decide (captureKey498 (a.frame.names.input a.binder) = captureKey498 (a.frame.input a.binder)) &&
  (checkG06VariableRecordHead498 a h &&
    checkG06LiteralWhereArguments498 p.old.state.core.current.ordinary a.frame.names.input a.clause.arguments)

theorem g06_variable_body_builds_its_own_correlated_reads498
    {p : FullProblem} (a : G06OriginalSite498 p) (h : G06VariableRecordHint498)
    (read : checkG06VariableRecordBody498 a h = true) :
    G06CorrelatedRead498 a := by
  simp only [checkG06VariableRecordBody498,Bool.and_eq_true,decide_eq_true_eq] at read
  exact ⟨g06_capture_key_injective498 read.1,
    g06_variable_record_checked_original_head_constructs_deep_head498
      ((g06_variable_record_head_checks_all_three_original_rows498 a h).mp read.2.1),
    a_checked_g06_literal_clause_keeps_the_original_child_arguments498 a read.2.2⟩

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
