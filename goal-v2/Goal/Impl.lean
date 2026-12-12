import Goal.Spec

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.Impl

-- The dot replaces this placeholder with the inference implementation.
/-- Reject every input while the inference implementation is pending. -/
def infer (_env : Env) (_e : Expr) : Except InferError Scheme :=
  .error .untypable

end Yulang.Goal.Impl
