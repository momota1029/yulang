import Std

namespace Dots.I137.C664

/-- A name for each of the two pointer-identity classes and an exact byte offset.
The names are abstract, not memory addresses or parent-occurrence indices. -/
structure Key where
  brand : Nat
  allocation : Nat
  start : Nat
  deriving DecidableEq, Repr

structure Leaf where
  allocation : Nat
  width : Nat
  deriving DecidableEq, Repr

def key (brand start : Nat) (n : Leaf) : Key :=
  ⟨brand, n.allocation, start⟩

def consumed (between : List Leaf) : Nat :=
  (between.map Leaf.width).sum

theorem zero_extent_iff (xs : List Leaf) :
    consumed xs = 0 ↔ ∀ n ∈ xs, n.width = 0 := by
  induction xs with
  | nil => simp [consumed]
  | cons x xs ih =>
      simpa [consumed, List.sum_cons, Nat.add_eq_zero_iff] using
        (fun _ : x.width = 0 => ih)

/-- Distinct sibling occurrences may share the identity key. The exact criterion
uses the earlier node and every intervening node/token width, not the later width. -/
theorem sibling_key_eq_iff (brand start : Nat) (a b : Leaf) (between : List Leaf) :
    key brand start a = key brand (start + a.width + consumed between) b ↔
    a.allocation = b.allocation ∧ a.width = 0 ∧ ∀ n ∈ between, n.width = 0 := by
  constructor
  · intro h
    have ha := congrArg Key.allocation h
    have hs := congrArg Key.start h
    change a.allocation = b.allocation at ha
    change start = start + a.width + consumed between at hs
    exact ⟨ha, by omega, (zero_extent_iff _).mp (by omega)⟩
  · rintro ⟨ha, hw, hs⟩
    simp [key, ha, hw, (zero_extent_iff _).mpr hs]

theorem foreign_brand (a b : Leaf) (brand other start stop : Nat)
    (h : brand ≠ other) : key brand start a ≠ key other stop b := by
  intro e
  exact h (congrArg Key.brand e)

def shift (delta : Nat) (k : Key) : Key :=
  { k with start := k.start + delta }

theorem common_shift_iff (delta : Nat) (a b : Key) :
    shift delta a = shift delta b ↔ a = b := by
  rcases a with ⟨ba, aa, sa⟩
  rcases b with ⟨bb, ab, sb⟩
  simp [shift]

/-- An indexed position can distinguish occurrences even when their keys
coincide. This is a local representation, not Rust's public recovery path. -/
structure Indexed where
  childIndex : Nat
  nodeKey : Key
  deriving DecidableEq

theorem collision_does_not_identify_sibling :
    ∃ a b : Indexed, a.childIndex ≠ b.childIndex ∧ a.nodeKey = b.nodeKey := by
  exact ⟨⟨0, key 9 20 ⟨8, 0⟩⟩, ⟨1, key 9 20 ⟨8, 0⟩⟩, by decide, rfl⟩

theorem middle_positive_separates :
    key 9 20 ⟨8, 0⟩ ≠ key 9 (20 + 0 + consumed [⟨99, 1⟩]) ⟨8, 0⟩ := by decide

#print axioms zero_extent_iff
#print axioms sibling_key_eq_iff
#print axioms foreign_brand
#print axioms common_shift_iff
#print axioms collision_does_not_identify_sibling
#print axioms middle_positive_separates
end Dots.I137.C664
