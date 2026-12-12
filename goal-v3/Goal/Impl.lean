import Goal.Spec

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.Impl

-- The dot replaces these placeholders with the inference and monomorphization implementations.
/-- Reject every input while the inference implementation is pending. -/
def infer (_env : Env) (_e : Expr) : Except InferError Scheme :=
  .error .untypable

/-- Return a unit literal while the monomorphization implementation is pending. -/
def monomorphize (_env : Env) (_e : Expr) : MonoExpr :=
  .lit .unit

end Yulang.Goal.Impl
