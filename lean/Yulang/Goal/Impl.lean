import Yulang.Goal.Spec

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.Impl

/-- Temporary executable inference entry point that rejects every input. -/
def infer (_env : Env) (_expr : Expr) : Except InferError Scheme :=
  .error .untypable

end Yulang.Goal.Impl
