import Yulang.GeneralDeclarativeI65I74G06WholeEndpoint499
import Yulang.GeneralDeclarativeI65I74G06RecursiveWhere499

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeAssembly320 (Head)
open GeneralDeclarativeSubstitution320 (EquationRead logical)
open GeneralDeclarativeI65 (DeepHead)
open GeneralNominalMaterialization (Mode)
open GeneralNominalCenteredHeadMatExpressions (Expr translate)
open GeneralDeclarationPatterns (Constructors Pattern)
open GeneralNominalInspection (Interpretation)
open OpenTail414 (checkGeneralWhereBounds496 check_general_where_bounds_exact496)
open CommonRoleOutermostResolver (All₂)
open RetainedFull445 (FullProblem)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)

inductive G06EquationWire499 where
  | particular (row : Nat)
  | structural (body : G06ReadWire499)

def checkG06Equation499 (s : GeneralDeclarativeHead320.State) (capture : Nat → Capture)
    (mode : Mode) (name : Nat) (code : Expr) : G06EquationWire499 → Bool
  | .particular row => checkG06ReadRow499 s row name (logical capture mode code)
  | .structural body => checkG06Read499 s capture mode name code body

theorem checked_g06_equation_replays_the_original_ordinary_judgment499
    (s : GeneralDeclarativeHead320.State) (capture : Nat → Capture)
    (mode : Mode) (name : Nat) (code : Expr) (w : G06EquationWire499)
    (yes : checkG06Equation499 s capture mode name code w = true) :
    EquationRead s capture mode name code := by
  cases w with
  | particular r =>
    exact .whole (List.mem_iff_getElem?.mpr ⟨r,checked_g06_read_row_at_exact_index499.mp yes⟩)
  | structural x => exact .structural (checked_g06_recursive_read_proves_existing_read499 _ _ _ _ _ _ yes)

theorem original_ordinary_equation_read_has_an_exact_g06_wire499
    {s : GeneralDeclarativeHead320.State} {capture : Nat → Capture}
    {mode : Mode} {name : Nat} {code : Expr} (given : EquationRead s capture mode name code) :
    ∃ w, checkG06Equation499 s capture mode name code w = true := by
  cases given with
  | whole row =>
    obtain ⟨r,seen⟩ := List.mem_iff_getElem?.mp row
    exact ⟨.particular r,checked_g06_read_row_at_exact_index499.mpr seen⟩
  | structural read =>
    obtain ⟨w,yes⟩ := existing_read_has_finite_g06_wire499 read
    exact ⟨.structural w,yes⟩

inductive G06CenterWire499 where
  | direct (actual : G06EquationWire499)
  | endpoints (low high : G06EquationWire499)

def checkG06OrdinaryHead499 (s : GeneralDeclarativeHead320.State) (cat : Constructors)
    (interp : Interpretation) (capture : Nat → Capture) (arg : Capture) (p : Pattern)
    (w : G06CenterWire499) : Bool :=
  match translate cat interp p with
  | none => false
  | some code =>
    checkGeneralWhereBounds496 s arg &&
      (match w with
       | .direct actual => checkG06Equation499 s capture .actual arg.center code actual
       | .endpoints low high => checkG06FrozenReads499 s capture code &&
          (checkG06Equation499 s capture .lower arg.lower code low &&
           checkG06Equation499 s capture .upper arg.upper code high))

theorem g06_arbitrary_ordinary_head_iff_finite_center_wire499
    (s : GeneralDeclarativeHead320.State) (cat : Constructors)
    (interp : Interpretation) (capture : Nat → Capture) (arg : Capture) (p : Pattern) :
    (∃ w, checkG06OrdinaryHead499 s cat interp capture arg p w = true) ↔
      Head s cat interp capture arg p := by
  constructor
  · rintro ⟨w,accepted⟩
    cases compiled : translate cat interp p with
    | none => simp [checkG06OrdinaryHead499,compiled] at accepted
    | some code =>
      cases w with
      | direct actual =>
        simp only [checkG06OrdinaryHead499,compiled,Bool.and_eq_true] at accepted
        exact ⟨(check_general_where_bounds_exact496 s arg).mp accepted.1,code,compiled,
          .direct (checked_g06_equation_replays_the_original_ordinary_judgment499 _ _ _ _ _ _ accepted.2)⟩
      | endpoints low high =>
        simp only [checkG06OrdinaryHead499,compiled,Bool.and_eq_true] at accepted
        let bound := (check_general_where_bounds_exact496 s arg).mp accepted.1
        exact ⟨bound,code,compiled,.endpoints bound
          ((g06_frozen_read_test_ranges_over_only_actual_mode_sensitive_binders499 s capture code).mp accepted.2.1)
          (checked_g06_equation_replays_the_original_ordinary_judgment499 _ _ _ _ _ _ accepted.2.2.1)
          (checked_g06_equation_replays_the_original_ordinary_judgment499 _ _ _ _ _ _ accepted.2.2.2)⟩
  · rintro ⟨bounds,code,compiled,center⟩
    have bounded := (check_general_where_bounds_exact496 s arg).mpr bounds
    cases center with
    | direct proof =>
      obtain ⟨w,yes⟩ := original_ordinary_equation_read_has_an_exact_g06_wire499 proof
      exact ⟨.direct w,by simp [checkG06OrdinaryHead499,compiled,bounded,yes]⟩
    | endpoints _ frozen low high =>
      obtain ⟨l,left⟩ := original_ordinary_equation_read_has_an_exact_g06_wire499 low
      obtain ⟨h,right⟩ := original_ordinary_equation_read_has_an_exact_g06_wire499 high
      have lock := (g06_frozen_read_test_ranges_over_only_actual_mode_sensitive_binders499 s capture code).mpr frozen
      exact ⟨.endpoints l h,by simp [checkG06OrdinaryHead499,compiled,bounded,lock,left,right]⟩

def checkG06OrdinaryHeadList499 (s : GeneralDeclarativeHead320.State) (cat : Constructors)
    (interp : Interpretation) (capture : Nat → Capture) :
    List Capture → List Pattern → List G06CenterWire499 → Bool
  | [], [], [] => true
  | a::as, p::ps, w::ws => checkG06OrdinaryHead499 s cat interp capture a p w &&
      checkG06OrdinaryHeadList499 s cat interp capture as ps ws
  | _, _, _ => false

theorem g06_arbitrary_ordinary_head_list_iff_finite_ordered_wire499
    (s : GeneralDeclarativeHead320.State) (cat : Constructors)
    (interp : Interpretation) (capture : Nat → Capture) (as : List Capture) (ps : List Pattern) :
    (∃ ws, checkG06OrdinaryHeadList499 s cat interp capture as ps ws = true) ↔
      All₂ (Head s cat interp capture) as ps := by
  constructor
  · induction as generalizing ps with
    | nil => cases ps with
      | nil => exact fun _ => .nil
      | cons _ _ => rintro ⟨w,yes⟩; cases w <;> contradiction
    | cons a as ih =>
      cases ps with
      | nil => rintro ⟨w,yes⟩; cases w <;> contradiction
      | cons p ps =>
        rintro ⟨w,yes⟩
        cases w with
        | nil => contradiction
        | cons w ws =>
          obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp yes
          exact .cons ((g06_arbitrary_ordinary_head_iff_finite_center_wire499 _ _ _ _ _ _).mp ⟨w,first⟩)
            (ih ps ⟨ws,rest⟩)
  · intro given
    induction given with
    | nil => exact ⟨[],rfl⟩
    | cons first _ ih =>
      obtain ⟨w,h⟩ := (g06_arbitrary_ordinary_head_iff_finite_center_wire499 _ _ _ _ _ _).mpr first
      obtain ⟨ws,rest⟩ := ih
      exact ⟨w::ws,Bool.and_eq_true_iff.mpr ⟨h,rest⟩⟩

def checkG06OriginalOrdinaryHeadList499 {p : FullProblem} (a : G06OriginalSite498 p) :
    List G06CenterWire499 → Bool :=
  let cur := p.old.state.core.current
  checkG06OrdinaryHeadList499 cur.ordinary (authoredRegistry cur).constructors
    (interpretation cur.environment.source.snapshot) a.frame.input
    p.old.root.demand.arguments a.frame.decl.head

theorem checked_g06_ordinary_head_list_is_original_deep_head499
    {p : FullProblem} (a : G06OriginalSite498 p) (w : List G06CenterWire499)
    (yes : checkG06OriginalOrdinaryHeadList499 a w = true) : G06OriginalHeadSpan499 a := by
  let cur := p.old.state.core.current
  have read := (g06_arbitrary_ordinary_head_list_iff_finite_ordered_wire499 cur.ordinary
    (authoredRegistry cur).constructors (interpretation cur.environment.source.snapshot)
    a.frame.input p.old.root.demand.arguments a.frame.decl.head).mp ⟨w,yes⟩
  exact GeneralDeclarativeNormalized320.ordered_map read (fun _ _ _ _ proof => DeepHead.ordinary proof)

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
