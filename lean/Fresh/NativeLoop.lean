import Fresh.ScalarCompact

/-! An i64 entry runs a block of tail calls without returning to the
    host. A chain returns both targets and the *same* remaining depth.
    Failure to represent a word asks the caller to replay the pure entry
    in arbitrary precision. No handler interaction can occur here. -/
namespace Fresh.Mono.Native
open Fresh.Effect.Branch.Regular.Nested.Args.Source.Link

def fits (x : Int) := decide (-9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807)

def operand (a : Operand) (x : Int) : Option Int :=
  match a with
  | .input => some x
  | .const k => if fits k then some k else none
  | .pred => if x = -9223372036854775808 then none else some (x-1)

theorem operand_exact {x : Int} (ok : fits x) (a) :
    operand a x = if fits (a.get x) then some (a.get x) else none := by
  cases a with
  | input => simp [operand,Operand.get,ok]
  | const => rfl
  | pred =>
    change (if x = -9223372036854775808 then none else some (x-1)) =
      if fits (x-1) then some (x-1) else none
    have eq : fits (x-1) = true ↔ x ≠ -9223372036854775808 := by
      simp only [fits,decide_eq_true_eq] at *
      constructor
      · intro h
        omega
      · intro h
        constructor <;> omega
    by_cases low : x = -9223372036854775808
    · rw [ite_eq_left low,ite_eq_right (fun h => eq.mp h low)]
    · rw [ite_eq_right low,ite_eq_left (eq.mpr low)]

inductive Exit where
  | retry
  | timeout
  | ret (word : Int)
  | chain (first second depth : Nat) (word : Int)
  deriving Repr, DecidableEq

abbrev Fetch := Nat → Option Code

def jump (f : Fetch) : Nat → Nat → Int → Exit
  | 0, _, _ => .timeout
  | d+1, pc, x => match f pc with
    | none => .retry
    | some b =>
      match b.select x with
      | .ret a => match operand a x with
        | none => .retry
        | some y => .ret y
      | .call i a => match operand a x with
        | none => .retry
        | some y => jump f d i y
      | .chain i j a => match operand a x with
        | none => .retry
        | some y => .chain i j d y

def Exit.Agrees (f : Fetch) (d : Nat) (s : Pending) (expected : Outcome Int) : Exit → Prop
  | .retry => True
  | .timeout => expected = .timeout
  | .ret w => 0 < weight d ∧ fits w ∧ expected = Mono.resume f s w
  | .chain i j k w => 2 * weight k < weight d ∧ fits w ∧
      expected = dispatch f k i w ((j,k)::s)

theorem jump_exact (f : Fetch) (d pc x s) (ok : fits x) :
    (jump f d pc x).Agrees f d s (dispatch f d pc x s) := by
  induction d generalizing pc x with
  | zero => rw [dispatch]; exact Eq.refl _
  | succ d ih =>
    rw [jump,dispatch]
    cases f pc with
    | none => trivial
    | some b =>
      simp only
      cases b.select x with
      | ret a =>
        simp only [operand_exact ok]
        by_cases h : fits (a.get x)
        · rw [ite_eq_left h]
          exact ⟨by simp [weight],h,by cases s with
          | nil => rfl
          | cons p s => cases p; rfl⟩
        · rw [ite_eq_right h]; trivial
      | chain i j a =>
        simp only [operand_exact ok]
        by_cases h : fits (a.get x)
        · rw [ite_eq_left h]
          exact ⟨by rw [weight]; omega,h,rfl⟩
        · rw [ite_eq_right h]; trivial
      | call i a =>
        simp only [operand_exact ok]
        by_cases h : fits (a.get x)
        · rw [ite_eq_left h]
          simp only
          have step := ih i _ h
          cases e : jump f d i (a.get x) <;> rw [e] at step
          · trivial
          · exact step
          · exact ⟨by rw [weight]; omega,step.2⟩
          · exact ⟨by rw [weight]; have := step.1; omega,step.2⟩
        · rw [ite_eq_right h]; trivial

end Fresh.Mono.Native
