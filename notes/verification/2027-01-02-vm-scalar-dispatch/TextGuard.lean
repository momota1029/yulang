/- Append to BitStore.lean after importing Yulang.JumpOperand. -/
namespace TextGuard
open Yulang.Jump.VM (Binary)
open Fresh.Interval.UnionFlow (Value)
open BitStore

-- Missing or tagged operands have already returned none. The original
-- instruction handles all misses and never observes a partial store.
def direct (x y : Value) : Option Bool :=
  match x, y with
  | .text a, .text b => some (decide (a = b))
  | _, _ => none

def reference (x y : Value) : Option Bool :=
  match Binary.eval .textEq x y with
  | .ok (.bit b) => some b
  | _ => none

theorem compare (x y : Value) : direct x y = reference x y := by
  cases x <;> cases y <;> rfl

-- Read both sources from the current execution. A missing operand,
-- failed notification or failed snapshot stops before the branch.
theorem compare_store {V S : Type} (s : State V S) (i pc : Nat)
    (left right : Option Value) (following : Option (Nat × Nat))
    (notify : Nat → Bool → S → Option S)
    (snapshot : Nat → (Nat → Cell V) → S → Option S) :
    (do
      let x ← left
      let y ← right
      let b ← direct x y
      let history ← notify i b s.log
      let log ← snapshot i s.cells history
      let t := put s i (update (s.cells i) b) log
      return (t, forward t.cells pc i b following))
    =
    (do
      let x ← left
      let y ← right
      let b ← reference x y
      let history ← notify i b s.log
      let log ← snapshot i s.cells history
      let t := put s i (.plain b) log
      return (t, guard t.cells pc following)) := by
  have same : direct = reference := funext fun x => funext (compare x)
  rw [same]
  cases left with
  | none => rfl
  | some x =>
    cases right with
    | none => rfl
    | some y =>
      cases h : reference x y with
      | none => simp [h]
      | some b => simpa only [Option.bind_eq_bind, Option.bind_some, h] using
          store_next s i pc b following notify snapshot

#print axioms compare
#print axioms compare_store
end TextGuard
