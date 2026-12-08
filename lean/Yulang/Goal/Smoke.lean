import Yulang.Goal.Impl

/-! Check declarative self-application and exercise the executable inference entry point. -/

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal

private def emptyEnv : Env := ⟨[], []⟩

-- Positive conclusions can read either requirement of the same parameter.
example : Typing emptyEnv (.lam (.app (.var 0) (.var 0)))
    (.arrow (.inter .int (.arrow .int .bool)) .bool) := by
  apply LocalTyping.lam
  apply LocalTyping.app (input := .int)
  · apply LocalTyping.var rfl
    apply BindingTyping.parameter
    intro depth probe holds
    cases depth <;> cases probe <;> simp_all [Probe.holdsAt, Probe.step]
    · rename_i result
      cases result <;> simp_all [Probe.step]
    · rename_i depth argument result
      constructor
      · intro test acceptsInt
        apply holds.1 test
        cases depth <;> cases test <;> simp_all [Probe.holdsAt, Probe.step]
      · have holdsResult := holds.2
        cases result <;> simp_all [Probe.step]
  · apply LocalTyping.var rfl
    apply BindingTyping.parameter
    intro depth probe holds
    cases depth <;> cases probe <;> simp_all [Probe.holdsAt, Probe.step]

-- The index rejects both connectives in the wrong position.
example : True := by
  fail_if_success
    have : MonoTy := .inter (.arrow .int .unit) (.arrow .bool .unit)
  fail_if_success
    have : MonoTy := .arrow (.union .int .bool) .unit
  trivial

-- Distinct primitive heads share only the trivial observation in this core.
example : Subtype .any (.union .int .bool) := by
  intro demand acceptsUnion depth probe required
  have holds := acceptsUnion depth probe required
  cases depth <;> cases probe <;> simp_all [Probe.holdsAt, Probe.step]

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
