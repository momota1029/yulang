import Goal.Impl
import Goal.ApplyPrincipal
import Goal.Main

set_option autoImplicit false
namespace Yulang.Goal
open Expr

private def env0 : Env := ⟨[], []⟩
private def outcome (e : Expr) : String :=
  match Impl.infer env0 e with
  | .ok _ => "ok"
  | .error .untypable => "untypable"

private def i (n : Int) : Expr := .lit (.int n)
private def tt : Expr := .lit (.bool true)
private def selfApp : Expr := .lam (.app (.var 0) (.var 0))
private def idE : Expr := .lam (.var 0)

-- expected untypable
#eval ("omega", outcome (.app selfApp selfApp))
#eval ("let-record-called", outcome (.letE (.record [(0, i 1)]) (.app (.var 0) (i 2))))
#eval ("dup-field-first-bool-called", outcome (.app (.field (.record [(7, tt), (7, i 9)]) 7) (i 1)))
#eval ("int-called", outcome (.app (.lam (.app (.var 0) (i 1))) (i 2)))
#eval ("missing-field", outcome (.app (.lam (.field (.var 0) 0)) (.record [(1, i 2)])))
#eval ("field-of-bool", outcome (.field (.app (.field (.record [(0, idE)]) 0) tt) 0))
#eval ("let-omega", outcome (.letE selfApp (.app (.var 0) (.var 0))))
#eval ("unit-called", outcome (.app (.lit .unit) (i 1)))
-- expected ok
#eval ("param-used-twice", outcome (.app (.lam (.record [(0, .app (.var 0) (i 1)), (1, .app (.var 0) tt)])) idE))
#eval ("let-poly", outcome (.letE idE (.record [(0, .app (.var 0) (i 1)), (1, .app (.var 0) tt)])))
#eval ("fn-and-record", outcome (.lam (.record [(0, .app (.var 0) (i 1)), (1, .field (.var 0) 0)])))
#eval ("let-alias-selfapp", outcome (.lam (.letE (.var 0) (.app (.var 0) (.var 0)))))
#eval ("deep-field", outcome (.lam (.field (.field (.var 0) 0) 0)))
#eval ("dup-field-first", outcome (.field (.record [(7, tt), (7, i 9)]) 7))

#print axioms Yulang.Goal.main
#print axioms Yulang.Goal.Impl.infer
#print axioms Yulang.Goal.Impl.implemented_returns_are_sound
#print axioms Yulang.Goal.ApplyPrincipal.returned_is_principal
#print axioms Yulang.Goal.ApplyPrincipal.fixed_statement_reduces_to_actual_completeness
#print axioms Yulang.Goal.ApplyPrincipal.complete_mixed_lambda_on_written_language
#print axioms Yulang.Goal.ApplyPrincipal.complete_value_let_on_written_language
#print axioms Yulang.Goal.ApplyPrincipal.complete_port_spine_lambda
#print axioms Yulang.Goal.ApplyPrincipal.complete_repeated_record_argument
#print axioms Yulang.Goal.ApplyPrincipal.complete_allocated_port_tree
#print axioms Yulang.Goal.ApplyPrincipal.complete_projected_open_data
#print axioms Yulang.Goal.ApplyPrincipal.complete_called_projected_open_arrow
end Yulang.Goal
