import Yulang.Goal.Core
import Yulang.CommonSignedResidual

/-!
# Future full-language soundness sketch

Owner review only. This module is outside the statement freeze. The integrated
syntax, environments, and independent judgment are still to be supplied.

In the handler rule, subtract only fully covered and visible operation keys
from the action row, then join the rows of the return and operation arms. The
shallow resumption keeps the original action computation. The handler rule
checks payload coverage and boundary permission before passing keys to the
subtraction operation. Operation-local quantification belongs in the typing
rules, and a scheme instance must preserve the correlations between value
types, family arguments, and rows.
-/

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.Effects

/-- The result row before subsumption, once operation coverage and visibility
have selected the eligible keys. The residual preserves protected occurrences. -/
def handlerRow (handled : List Nat) (action returned operations : Common.Row) : Common.Row :=
  Common.rowJoin (CommonSignedRows.commonResidual handled action)
    (Common.rowJoin returned operations)

/-- Slots for the future integrated definitions. A computation is a value type
paired with its immediate effect row. The instance relation interprets both
components together. -/
structure Language where
  Env : Type
  Expr : Type
  Scheme : Type
  Typing : Env → Expr → Common.Ty → Common.Row → Prop
  Instance : Scheme → Common.Ty → Common.Row → Prop

set_option warningAsError false in
/-- Placeholder for the future inference entry point after any resumption
needed to discharge open obligations. -/
opaque infer (language : Language) (_env : language.Env) (_expr : language.Expr) :
    Except InferError language.Scheme := by
  sorry

set_option warningAsError false in
/-- Future only. An inferred scheme is inhabited, and every joint instance of
its value type and immediate effect row is declaratively derivable. -/
theorem infer_sound (language : Language) (env : language.Env) (expr : language.Expr)
    (scheme : language.Scheme) (success : infer language env expr = .ok scheme) :
    (∃ type row, language.Instance scheme type row) ∧
      ∀ type row, language.Instance scheme type row → language.Typing env expr type row := by
  sorry

end Yulang.Goal.Effects
