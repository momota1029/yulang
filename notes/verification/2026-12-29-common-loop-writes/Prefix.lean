import Std

namespace CommonStore

def count (first : Int) (len requested : Nat) :=
  if first < 0 then 0 else min requested (len - first.toNat)

variable {first : Int} {len requested k : Nat}

theorem bounded (h : k < count first len requested) :
    k < requested ∧ 0 ≤ first + k ∧ first + k < len := by
  unfold count at h
  split at h <;> omega

theorem stopped (short : count first len requested < requested) :
    first + count first len requested < 0 ∨
    len ≤ first + count first len requested := by
  unfold count at *
  split <;> split at short <;> omega

/-- Any previously committed prefix remains possible. The first store
    outside the column would have to occur in any longer prefix. -/
theorem exact :
    k ≤ count first len requested ↔
    k ≤ requested ∧ ∀ i : Nat, i < k → 0 ≤ first + i ∧ first + i < len := by
  constructor
  · intro h
    constructor
    · unfold count at h
      split at h <;> omega
    · exact fun i hi => (bounded (Nat.lt_of_lt_of_le hi h)).2
  · rintro ⟨h, all⟩
    by_cases eq : k = 0
    · omega
    have lo := (all 0 (by omega)).1
    have hi := (all (k-1) (by omega)).2
    unfold count
    split <;> omega

#print axioms bounded
#print axioms stopped
#print axioms exact
end CommonStore
