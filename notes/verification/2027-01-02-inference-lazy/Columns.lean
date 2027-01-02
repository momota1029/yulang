import Std

/- Each omitted positive scalar is a fresh variable with only a lower
   bound. The caller can observe the selected value and the ENTIRE
   unchanged context, but cannot inspect the remaining columns. -/
namespace Columns

variable {Key Val Ctx : Type} [DecidableEq Key]
variable (le : Val → Val → Prop) (refl : ∀ v, le v v)

def full (keep : Key) (live : Ctx → Val → Prop) (lower : Key → Val)
    (ctx : Ctx) (result : Val) :=
  ∃ fields : Key → Val, fields keep = result ∧ live ctx (fields keep) ∧
    ∀ i, i ≠ keep → le (lower i) (fields i)

include refl in
theorem project (keep : Key) (live : Ctx → Val → Prop) (lower : Key → Val)
    (ctx : Ctx) (result : Val) :
    full le keep live lower ctx result ↔ live ctx result := by
  constructor
  · rintro ⟨fields, h, checks, _⟩
    exact h ▸ checks
  · intro checks
    refine ⟨fun i => if i = keep then result else lower i, ?_, ?_, ?_⟩
    · simp
    · simpa using checks
    · intro i hi
      simpa [hi] using refl (lower i)

-- A kept opening may allocate more than one port. Compare the
-- first kept slot and the next free slot for any such width.
theorem offsets (base left kept right : Nat) :
    (base + left, base + (left + kept + right)) =
    (base + left, base + kept + (left + right)) := by
  congr 1
  omega

-- A relay expands a fresh product of leaf slots. Under this
-- hypothesis charge the ENTIRE shape to that wave, even on reuse.
theorem relay (limit charged left right : Nat) :
    (left + 1 + right ≤ limit - charged ↔
      1 + left + right ≤ limit - charged) ∧
    charged + (left + 1 + right) = charged + (left + right) + 1 := by
  omega

-- Missing the second gap is observable at the finite-tree limit.
example : 128 * 33 > 4096 ∧ 1 * 33 ≤ 4096 := by decide

#print axioms project
#print axioms offsets
#print axioms relay
end Columns
