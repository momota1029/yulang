import Yulang.RegisterLoops

namespace RemainderTest
open Yulang.RegisterLoops

theorem raw (x : Int64) (k : Nat) (h : k ≤ 63) :
    (x.toBitVec.toNat &&& (2 ^ k - 1)) = 0 ↔
    ((2 ^ k : Nat) : Int) ∣ x.toInt := by
  rw [Nat.and_two_pow_sub_one_eq_mod, ← Nat.dvd_iff_mod_eq_zero,
      ← Int.natCast_dvd_natCast, ← Int64.toInt_toBitVec x, BitVec.toInt_eq_msb_cond]
  split
  · have full : ((2 ^ k : Nat) : Int) ∣ ((2 ^ 64 : Nat) : Int) :=
      Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 (by omega))
    constructor
    · exact fun a => Int.dvd_sub a full
    · intro a
      simpa using Int.dvd_add a full
  · exact Iff.rfl

theorem zero (x d q r : Int64) (k : Nat) (h : k ≤ 63)
    (sign : d.toInt = ((2 ^ k : Nat) : Int) ∨
            d.toInt = -((2 ^ k : Nat) : Int))
    (ok : checked x d = some (q,r)) :
    (x.toBitVec.toNat &&& (2 ^ k - 1)) = 0 ↔ r = 0 := by
  have rem := (division x d q r ok).2.2
  rw [raw x k h, ← Int64.toInt_inj, rem, Int64.toInt_zero, ← Int.dvd_iff_tmod_eq_zero]
  rcases sign with e | e
  · rw [e]
  · rw [e, Int.neg_dvd]

#print axioms raw
#print axioms zero
end RemainderTest
