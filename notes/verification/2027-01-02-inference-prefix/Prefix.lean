import Std

/-!
An event is an exact comparable identity, kept in allocation order.
Run this model separately on reference keys and on binding origins.
A trusted append preserves both old prefixes in full, including their order.
An overwrite, removal or unverified bulk update requires a fresh snapshot.
The Rust mutation discipline and the meaning of identities are assumptions.
-/
namespace Yuami.Prefix

variable {α : Type}

inductive Cut (α : Type) where
  | append (saved current : List α)
  | rebuild (saved current : List α)

def Cut.next (a b : List α) : Cut α → List α × List α
  | .append x y => (a ++ x, b ++ y)
  | .rebuild x y => (x, y)

variable [DecidableEq α]

def equal (x y : List α) : Bool := if x = y then true else false

theorem equal_iff (x y : List α) : equal x y = true ↔ x = y := by
  rw [equal]
  split
  · next h => exact ⟨fun _ => h, fun _ => rfl⟩
  · next h => exact ⟨(fun e => nomatch e), fun e => (h e).elim⟩

def Cut.check : Cut α → Bool
  | .append x y => equal x y
  | .rebuild x y => equal x y

omit [DecidableEq α] in
theorem suffix {a b : List α} (matched : a = b) (x y : List α) :
    x = y ↔ a ++ x = b ++ y := by
  cases matched
  constructor
  · intro h
    rw [h]
  · induction a with
    | nil => exact fun h => h
    | cons _ _ ih => exact fun h => ih (List.cons.inj h).2

theorem exactCheck {a b : List α} (matched : a = b) (c : Cut α) :
    c.check = true ↔ (c.next a b).1 = (c.next a b).2 := by
  cases c with
  | append x y => exact (equal_iff x y).trans (suffix matched x y)
  | rebuild x y => exact equal_iff x y

/-- Stop on the first mismatch. Each accepted cut validates the next prefix. -/
def accepted (fast : Bool) (a b : List α) : List (Cut α) → Nat
  | [] => 0
  | c :: cs =>
    let (u, v) := c.next a b
    let ok := bif fast then c.check else equal u v
    if ok then 1 + accepted fast u v cs else 0

theorem sameBoundary {a b : List α} (matched : a = b) (cs : List (Cut α)) :
    accepted true a b cs = accepted false a b cs := by
  induction cs generalizing a b with
  | nil => rfl
  | cons c cs ih =>
    rw [accepted, accepted]
    dsimp only
    split
    · next h =>
      have eq := (exactCheck matched c).mp h
      split
      · rw [ih eq]
      · next fail => exact (fail ((equal_iff _ _).mpr eq)).elim
    · next h =>
      split
      · next ok => exact (h ((exactCheck matched c).mpr ((equal_iff _ _).mp ok))).elim
      · rfl

/-- An equal-length replacement followed by the same suffix is not an append. -/
theorem replaced :
    ([0, 2] : List Nat).length = [1, 2].length ∧
    ([0, 2] : List Nat).drop 1 = [1, 2].drop 1 ∧
    accepted true [0] [0] [.rebuild [0, 2] [1, 2]] = 0 :=
  ⟨rfl, rfl, rfl⟩

#print axioms equal_iff
#print axioms suffix
#print axioms exactCheck
#print axioms sameBoundary
#print axioms replaced
end Yuami.Prefix
