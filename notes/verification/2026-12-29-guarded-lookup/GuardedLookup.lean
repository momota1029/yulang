import Yulang.RegisterCalls

/-! An indexed candidate may be tried only if the visibility check
agrees. The fallback still has the original request. For a crossed
boundary this result takes the result of the signed scan as an input. -/
namespace GuardedLookup
open Yulang.RegisterCalls

variable {κ R : Type} [DecidableEq κ]

def run (key : κ) (frames : List (Event κ)) (plain : Bool)
    (signed : Unit → Option Nat) (tryReply : Nat → Option R)
    (slow : Option Nat → R) : R :=
  let retry := fun _ : Unit => slow (if plain then scan key frames else signed ())
  match (column key frames).head? with
  | none => retry ()
  | some i =>
    match tryReply i with
    | none => retry ()
    | some r => if plain || signed () == some i then r else retry ()

-- Trying a reply means checking all its operands without a store.
-- Only the chosen installation can change the machine.
theorem checked (key : κ) (frames : List (Event κ)) (plain : Bool)
    (signed : Unit → Option Nat) (tryReply : Nat → Option R)
    (slow : Option Nat → R)
    (exact : ∀ i r, tryReply i = some r → r = slow (some i)) :
    run key frames plain signed tryReply slow =
      slow (if plain then scan key frames else signed ()) := by
  unfold run
  rw [head_eq]
  cases h : scan key frames with
  | none => rfl
  | some i =>
    cases e : tryReply i with
    | none => simp [e]
    | some r =>
      simp only [e]
      rw [exact i r e]
      cases plain
      · by_cases eq : signed () = some i <;> simp [eq]
      · simp

#print axioms checked
end GuardedLookup
