import Yulang.I146FamilyDataSourceC701

/-! These trees are compiled by the existing family visit operation:
one constructor pass, one actual source-index lookup, no precomputed
expected public code or solver answer in the source input. -/
namespace Yulang.I146.C701.FamilyData

open Core.PresenceGeneration (CompTerm TyTerm RowTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C688
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.Emitter.FiniteAdapter (lowerTest obvious)
open Yulang.I145.C696.Readback (codeSlots typeSlots rowSlots)
open Yulang.I146.C700.Certified (putCenters)
open Yulang.I146.C698.Shared.Assembly (Port)
open Yulang.I144.C690.FamilySemantics (productComp)

variable {n : Nat} {table : List (SymbolicCenter.Ref n)}

def trivialUnit : Need n := .val (.base .unit) (.base .unit)

def Expr.step : Expr table → Step n
  | .lit b => .pure (.base b)
  | .emptyRecord => .pure .exactEmpty
  | .request _ d _ => ⟨⟨.var (centerName d.center),.var (.operation d.declaration)⟩,[trivialUnit],none⟩
  | .pair l r => Step.combine .pair l.step r.step
  | .variant label a => ⟨⟨.variant label a.step.code.ty,a.step.code.row⟩,a.step.needs,none⟩

theorem visit_family_data (e : Expr table) (env : List (Saved n)) (site : Nat) :
    visit table env e.ast site = some (e.step,site) := by
  induction e with
  | lit b => rfl
  | emptyRecord => rfl
  | request op d found =>
    simp [Expr.ast,Expr.step,visit,request,lookup,found,bind,Option.pure_def,
      Step.pure,CompTerm.pure,join,trivialUnit]
  | pair l r il ir => simp [Expr.ast,Expr.step,visit,il,ir,bind,Option.pure_def]
  | variant tag a ih => simp [Expr.ast,Expr.step,visit,ih,bind,Option.pure_def]

theorem needs_are_only_unit (e : Expr table) : ∀ q ∈ e.step.needs, q = trivialUnit := by
  induction e with
  | lit b | emptyRecord => intro _ h; cases h
  | request op d found => exact fun q h => List.mem_singleton.mp h
  | pair l r il ir => exact fun q h => (List.mem_append.mp h).elim (il q) (ir q)
  | variant k a ih => exact ih

theorem named_eval_is_model (e : Expr table) (v : Fin n → Common.Ty) (free : Nat → Computation) :
    e.step.code.eval Common.model (decode v free) = e.model v := by
  induction e with
  | lit b => rfl
  | emptyRecord => rfl
  | request op d found => rfl
  | pair l r il ir =>
    have combine (x y : Step n) :
        (Step.combine .pair x y).code.eval Common.model (decode v free) =
          productComp (x.code.eval Common.model (decode v free)) (y.code.eval Common.model (decode v free)) :=
      Prod.ext rfl (eval_join _ _ _)
    rw [Expr.step,combine,il,ir]
    rfl
  | variant tag a ih =>
    change (Common.variant tag (a.step.code.eval Common.model (decode v free)).1,
      (a.step.code.eval Common.model (decode v free)).2) =
      (Common.variant tag (a.model v).1,(a.model v).2)
    rw [ih]

def noLocal : Name n → Prop
  | .parameter (.localSlot _) => False
  | _ => True

def CodeNoLocal (c : Code n) : Prop := ∀ k ∈ codeSlots c, noLocal k

theorem both_names {a b : List (Name n)}
    (ha : ∀ k ∈ a, noLocal k) (hb : ∀ k ∈ b, noLocal k) :
    ∀ k ∈ a++b, noLocal k := fun k m => (List.mem_append.mp m).elim (ha k) (hb k)

theorem join_uses_only_named {a b : Row n}
    (ha : ∀ k ∈ rowSlots a, noLocal k) (hb : ∀ k ∈ rowSlots b, noLocal k) :
    ∀ k ∈ rowSlots (join a b), noLocal k := by
  cases a <;> cases b <;> simp only [join] <;>
    first | exact ha | exact hb | (split; exact ha; exact both_names ha hb)

theorem no_free_slot (e : Expr table) : CodeNoLocal e.step.code := by
  induction e with
  | lit b | emptyRecord => intro _ m; cases m
  | request op d found =>
    intro k h
    rcases List.mem_append.mp h with left | right
    · rw [List.mem_singleton.mp left]
      trivial
    · rw [List.mem_singleton.mp right]
      trivial
  | pair l r il ir =>
    exact both_names (both_names (fun k m => il k (List.mem_append_left _ m))
      (fun k m => ir k (List.mem_append_left _ m)))
      (join_uses_only_named (fun k m => il k (List.mem_append_right _ m))
        (fun k m => ir k (List.mem_append_right _ m)))
  | variant k a ih => exact ih

end Yulang.I146.C701.FamilyData
