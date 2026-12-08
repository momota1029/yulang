import Goal.Impl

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
    intro casts depth probe holds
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
    intro casts depth probe holds
    cases depth <;> cases probe <;> simp_all [Probe.holdsAt, Probe.step]

-- The index rejects both connectives in the wrong position.
example : True := by
  fail_if_success
    have : MonoTy := .inter (.arrow .int .unit) (.arrow .bool .unit)
  fail_if_success
    have : MonoTy := .arrow (.union .int .bool) .unit
  trivial

private def intToBool : CastTable
  | .int, .bool => True
  | _, _ => False

-- A later int-to-bool cast lets each union member satisfy the bool demand.
example : ¬ Subtype .any (.union .int .bool) := by
  intro subtype
  have unionAccepts : Accepts intToBool (.union .int .bool) .bool := by
    intro depth probe required
    cases depth <;> cases probe <;>
      simp_all [Probe.holdsAt, Probe.step, CastTable.empty, intToBool]
  have anyAccepts := subtype intToBool .bool unionAccepts
  exact anyAccepts 0 .bool (Or.inl rfl)

-- Bottom passes every observation in every cast table.
example : Subtype .never (.union .int .bool) := by
  intro casts demand _ depth probe _
  cases depth <;> cases probe <;> simp [Probe.holdsAt, Probe.step]

-- If both union branches pass an observation, the integer branch passes it.
example : Subtype .int (.union .int .bool) := by
  intro casts demand unionAccepts depth probe required
  have holds := unionAccepts depth probe required
  cases depth <;> cases probe <;> simp_all [Probe.holdsAt, Probe.step]

-- Top cannot be passed where an integer is demanded in any cast table.
example (casts : CastTable) : ¬ Accepts casts .any .int := by
  intro accepts
  exact accepts 0 .int (Or.inl rfl)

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
