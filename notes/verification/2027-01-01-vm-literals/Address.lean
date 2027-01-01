import Yulang.ScriptBatches

/-! Address a private initializer in an image with a fixed public prefix.
The values in that image are universally quantified after preparation. -/
open Yulang.ScriptBatches
namespace LiteralAddress

structure Address where
  body : UInt32
  offset : UInt8

def prepare (base slot offset : Nat) : Option Address :=
  if base + slot < UInt32.size ∧ offset < UInt8.size then
    some ⟨UInt32.ofNat (base + slot), UInt8.ofNat offset⟩
  else none

variable {S V : Type}

theorem read_exact {base slot offset : Nat} {a : Address}
    (ok : prepare base slot offset = some a)
    (read : Nat → Nat → Option V) :
    read a.body.toNat a.offset.toNat = read (base + slot) offset := by
  unfold prepare at ok
  split at ok
  · next h =>
    cases ok
    change read ((base + slot) % UInt32.size) (offset % UInt8.size) = _
    rw [Nat.mod_eq_of_lt h.1, Nat.mod_eq_of_lt h.2]
  · contradiction

/-- One possible lane uses a live register on one arm and a prepared
literal on the other. The other lanes may depend on its output. -/
theorem batch_exact {base slot offset : Nat} {a : Address}
    (ok : prepare base slot offset = some a)
    (read : Nat → Nat → Option V) (cell : S → Option V)
    (test : S → Option Bool) (write : Nat → V → S → S)
    (stable : ∀ i, slot ≤ i → ∀ v s, test (write i v s) = test s)
    (rest : List (Lane S V)) (s : S) (b : Bool) (bit : test s = some b) :
    together write b
      ((fun flag r => if flag then cell r else read a.body.toNat a.offset.toNat) :: rest) slot s =
    separate test write
      ((fun flag r => if flag then cell r else read (base + slot) offset) :: rest) slot s := by
  rw [read_exact ok read]
  exact select_exact test write slot stable _ slot s b (Nat.le_refl _) bit

#print axioms read_exact
#print axioms batch_exact
end LiteralAddress
