import Yulang.Goal.Impl

/-! Evaluate the inference entry point on closed examples and an unbound variable. -/

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal

private def emptyEnv : Env := ⟨[], []⟩

private def outcome (expr : Expr) : String :=
  match Impl.infer emptyEnv expr with
  | .ok _ => "ok"
  | .error .untypable => "untypable"

-- Expected with a complete implementation: "ok".
#eval outcome (.lit (.int 1))
#eval outcome (.lam (.var 0))
#eval outcome (.lam (.app (.var 0) (.var 0)))

-- Expected: "untypable".
#eval outcome (.var 0)

end Yulang.Goal
