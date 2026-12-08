import Goal.Spec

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
have selected the eligible keys. The supplied residual must preserve protected
occurrences. -/
def handlerRow {Row : Type} (join : Row → Row → Row)
    (residual : List Nat → Row → Row) (handled : List Nat)
    (action returned operations : Row) : Row :=
  join (residual handled action) (join returned operations)

/-- Slots for the future integrated definitions. A computation is a value type
paired with its immediate effect row. The instance relation interprets both
components together. -/
structure Language where
  Env : Type
  Expr : Type
  Ty : Type
  Row : Type
  Scheme : Type
  Typing : Env → Expr → Ty → Row → Prop
  Instance : Scheme → Ty → Row → Prop

/-- Future soundness obligation. Every successful inference produces a scheme
with an instance, and every joint instance of its value type and immediate
effect row is declaratively derivable. -/
def InferSound (language : Language)
    (infer : language.Env → language.Expr → Except InferError language.Scheme) : Prop :=
  ∀ env expr scheme, infer env expr = .ok scheme →
    (∃ type row, language.Instance scheme type row) ∧
      ∀ type row, language.Instance scheme type row → language.Typing env expr type row

end Yulang.Goal.Effects
