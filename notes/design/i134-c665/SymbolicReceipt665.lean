import KernelEffectCodec665

namespace Dots.I134.C665
open Yulang.Effects

abbrev SourceExpr (Variable : Type) := RowExpr Variable SourceEffect
abbrev CodeExpr (Variable : Type) := RowExpr Variable ShippedEffect

/-- Preserve shared variable names and all local scopes; only concrete keys
and the corresponding filter permissions are transported. -/
def packExpr : SourceExpr V → CodeExpr V
  | .empty => .empty
  | .head k => .head (packEffect k)
  | .var x => .var x
  | .union l r => .union (packExpr l) (packExpr r)
  | .protect i p r => .protect i (codePermission p) (packExpr r)
  | .release i r => .release i (packExpr r)
  | .residual h r => .residual (h.map packEffect) (packExpr r)

def packEnvironment (env : V → SourceEffects) (x : V) :
    Yulang.Effects.Row ShippedEffect :=
  (env x).map packOccurrence

theorem eval_receipt (env : V → SourceEffects) (row : SourceExpr V) :
    RowExpr.eval (packEnvironment env) (packExpr row) =
      (RowExpr.eval env row).map packOccurrence := by
  induction row with
  | empty => rfl
  | head k => rfl
  | var x => rfl
  | union l r hl hr => simp [RowExpr.eval, packExpr, hl, hr]
  | protect i p r ih =>
    simp only [packExpr, RowExpr.eval, ih]
    exact protect_exports i p _
  | release i r ih =>
    simp only [packExpr, RowExpr.eval, ih]
    exact releases_export i _
  | residual h r ih =>
    simp only [packExpr, RowExpr.eval, ih]
    exact residual_exports h _

theorem receipt_subst (s : V → SourceExpr W) (row : SourceExpr V) :
    packExpr (RowExpr.subst s row) =
      RowExpr.subst (fun x => packExpr (s x)) (packExpr row) := by
  induction row <;> simp_all [RowExpr.subst, packExpr]

theorem receipt_eval_subst (s : V → SourceExpr W) (env : W → SourceEffects)
    (row : SourceExpr V) :
    RowExpr.eval (packEnvironment env)
      (RowExpr.subst (fun x => packExpr (s x)) (packExpr row)) =
      (RowExpr.eval env (RowExpr.subst s row)).map packOccurrence := by
  rw [← receipt_subst, eval_receipt]

/-- For every already supplied valuation of the common row variables and
every two row expressions, transport reflects and preserves extensional
row inclusion. Does not choose a default value for an unused variable. -/
theorem symbolic_covariance_exact (env : V → SourceEffects) (l u : SourceExpr V) :
    Yulang.Effects.RowSubset
      (RowExpr.eval (packEnvironment env) (packExpr l))
      (RowExpr.eval (packEnvironment env) (packExpr u)) ↔
    Yulang.Effects.RowSubset (RowExpr.eval env l) (RowExpr.eval env u) := by
  rw [eval_receipt,eval_receipt,row_subset_preserved]

theorem substituted_symbolic_covariance_exact (s : V → SourceExpr W)
    (env : W → SourceEffects) (l u : SourceExpr V) :
    Yulang.Effects.RowSubset
      (RowExpr.eval (packEnvironment env)
        (RowExpr.subst (fun x => packExpr (s x)) (packExpr l)))
      (RowExpr.eval (packEnvironment env)
        (RowExpr.subst (fun x => packExpr (s x)) (packExpr u))) ↔
    Yulang.Effects.RowSubset
      (RowExpr.eval env (RowExpr.subst s l))
      (RowExpr.eval env (RowExpr.subst s u)) := by
  rw [receipt_eval_subst,receipt_eval_subst,row_subset_preserved]

#print axioms eval_receipt
#print axioms receipt_subst
#print axioms receipt_eval_subst
#print axioms symbolic_covariance_exact
#print axioms substituted_symbolic_covariance_exact
end Dots.I134.C665
