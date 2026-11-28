import Yulang.GeneralDeclarativeI65I74G06RecursiveRead499

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeHead320 (Equation Read byMode)
open GeneralDeclarativeWhere319 (Capture)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralNominalMaterialization (Mode)
open GeneralDeclarativeBounds319 (Bound)
open GeneralDeclarativeWitnessBound349 (Path replay check)

/-- Completeness is for the existing finite `Bound` judgment, not semantic
subtyping. In particular it does not give RHS aliases an ordinary bound
that was not separately derived. -/
theorem ordinary_bound_has_exact_indexed_replay499
    (s : GeneralDeclarativeHead320.State) {a b : Nat} (h : Bound s.normal a b) :
    ∃ p : Path, ∃ hb : Bound s.normal a b, replay s p = some ⟨a,b,hb⟩ := by
  induction h with
  | refl n => exact ⟨.refl n, .refl n,rfl⟩
  | interval seen =>
    obtain ⟨i,good⟩ := List.mem_iff_getElem?.mp seen
    exact ⟨.interval i, .interval seen, by unfold replay; split <;> simp_all⟩
  | constraint seen =>
    obtain ⟨i,good⟩ := List.mem_iff_getElem?.mp seen
    exact ⟨.constraint i, .constraint seen, by unfold replay; split <;> simp_all⟩
  | trans left right ihLeft ihRight =>
    obtain ⟨l,_,hl⟩ := ihLeft
    obtain ⟨r,_,hr⟩ := ihRight
    exact ⟨.compose l r,.trans left right,by simp [replay,hl,hr]⟩

theorem ordinary_bound_has_finite_check499
    (s : GeneralDeclarativeHead320.State) {a b : Nat} (h : Bound s.normal a b) :
    ∃ p : Path, check s a b p = true := by
  obtain ⟨p,_,hr⟩ := ordinary_bound_has_exact_indexed_replay499 s h
  exact ⟨p, by simp [check,hr]⟩

private theorem buildForest (s : GeneralDeclarativeHead320.State) (capture : Nat → Capture) (mode : Mode)
    {n : Nat} (names : Fin n → Nat) (codes : Fin n → Expr)
    (each : ∀ i, ∃ wire, checkG06Read499 s capture mode (names i) (codes i) wire = true) :
    ∃ forest, forest.names = List.ofFn names ∧
      checkG06ReadForest499 s capture mode (List.ofFn codes) forest = true := by
  induction n with
  | zero => exact ⟨.nil,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨f,hf,ok⟩ := ih (fun i => names i.succ) (fun i => codes i.succ) (fun i => each i.succ)
    obtain ⟨w,hw⟩ := each 0
    refine ⟨.cons (names 0) w f,?_,?_⟩
    · simp only [G06ReadForest499.names,List.ofFn_succ,hf]
    · rw [List.ofFn_succ]
      exact Bool.and_eq_true_iff.mpr ⟨hw,ok⟩

/-- Complete for ordinary constructor/lexical reads of an arbitrary existing
expression, in the same mode, from this actual state. Witnesses give the exact
indices, not a replacement state or an independently fitted model. -/
theorem existing_read_has_finite_g06_wire499
    {s : GeneralDeclarativeHead320.State} {capture : Nat → Capture} {mode : Mode}
    {name : Nat} {code : Expr} (read : Read s capture mode name code) :
    ∃ w, checkG06Read499 s capture mode name code w = true := by
  induction read with
  | capture lo hi =>
    obtain ⟨l,hl⟩ := ordinary_bound_has_finite_check499 s lo
    obtain ⟨r,hr⟩ := ordinary_bound_has_finite_check499 s hi
    exact ⟨.capture l r,Bool.and_eq_true_iff.mpr ⟨hl,hr⟩⟩
  | primitive names codes row _ ih =>
    obtain ⟨f,positions,ok⟩ := buildForest s capture _ names codes ih
    obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp row
    refine ⟨.app i f,Bool.and_eq_true_iff.mpr ⟨?_,ok⟩⟩
    apply checked_g06_read_row_at_exact_index499.mpr
    rw [positions,List.map_ofFn]
    have hComp : Expr.variable ∘ names = (fun i => Expr.variable (names i)) := rfl
    rw [hComp]
    exact atIndex
  | nominal names codes row _ ih =>
    obtain ⟨f,positions,ok⟩ := buildForest s capture .actual names codes ih
    obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp row
    refine ⟨.app i f,Bool.and_eq_true_iff.mpr ⟨?_,ok⟩⟩
    apply checked_g06_read_row_at_exact_index499.mpr
    rw [positions,List.map_ofFn]
    have hComp : Expr.variable ∘ names = (fun i => Expr.variable (names i)) := rfl
    rw [hComp]
    exact atIndex
  | record row _ _ ihLeft ihRight =>
    obtain ⟨l,hl⟩ := ihLeft
    obtain ⟨r,hr⟩ := ihRight
    obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp row
    exact ⟨.binary i _ _ l r, Bool.and_eq_true_iff.mpr
      ⟨checked_g06_read_row_at_exact_index499.mpr atIndex,Bool.and_eq_true_iff.mpr ⟨hl,hr⟩⟩⟩
  | variant row _ ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp row
    exact ⟨.unary i _ w,Bool.and_eq_true_iff.mpr ⟨checked_g06_read_row_at_exact_index499.mpr atIndex,hw⟩⟩
  | join row _ _ ihLeft ihRight =>
    obtain ⟨l,hl⟩ := ihLeft
    obtain ⟨r,hr⟩ := ihRight
    obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp row
    exact ⟨.binary i _ _ l r, Bool.and_eq_true_iff.mpr
      ⟨checked_g06_read_row_at_exact_index499.mpr atIndex,Bool.and_eq_true_iff.mpr ⟨hl,hr⟩⟩⟩

theorem g06_recursive_ordinary_read_exactly_finite_wire499
    (s : GeneralDeclarativeHead320.State) (capture : Nat → Capture)
    (mode : Mode) (name : Nat) (code : Expr) :
    (∃ w, checkG06Read499 s capture mode name code w = true) ↔ Read s capture mode name code :=
  ⟨fun ⟨w,ok⟩ => checked_g06_recursive_read_proves_existing_read499 s capture mode name code w ok,
    existing_read_has_finite_g06_wire499⟩

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
