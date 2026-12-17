import Yulang.Binary64Cast

/-!
# Bounds at the fixed-width implementation boundary

`clipped` operates on the two bit lengths and never forms their sum.
`small` justifies the native `u128` path even when a shift is needed.
`integer_eq` removes both the division and the allocation of a denominator.
The leading word and every subsequent arithmetic result fit in `u64`.
-/
namespace Yulang.Binary64Bands

open Binary64Rounding

def bits (p : Nat) := if p = 0 then 0 else p.log2+1

def clipped (pb db : Nat) :=
  if db ≤ pb then min (pb-db) 1025 + 1021 else 1021 - (db-pb)

theorem clipped_eq {p d : Nat} (hp : 0 < p) (hd : 0 < d) :
    clipped (bits p) (bits d) = min (shift p d) 2046 := by
  simp only [bits,ite_eq_right (Nat.ne_of_gt hp),ite_eq_right (Nat.ne_of_gt hd),clipped,shift]
  split <;> omega

theorem shift_bounds {s : Nat} (h : s < 2046) :
    1075-s ≤ 1075 ∧ s-1075 ≤ 970 ∧ s+1 ≤ 2046 := by omega

theorem fits_bits (p : Nat) : p < 2 ^ bits p := by
  unfold bits
  split
  · simp_all
  · exact Nat.lt_log2_self

theorem shifted_lt {p k w : Nat} (h : bits p + k ≤ w) : p * 2^k < 2^w := by
  have hp := Nat.mul_lt_mul_of_pos_right (fits_bits p) (Nat.two_pow_pos k)
  rw [← Nat.pow_add] at hp
  exact Nat.lt_of_lt_of_le hp (Nat.pow_le_pow_right (by decide) h)

theorem small {p d : Nat} (hp : 0 < p) (hd : 0 < d)
    (pm : bits p ≤ 64) (dm : bits d ≤ 64) :
    let s := shift p d
    s ≤ 1075 + 63 ∧ 1075 - s < 128 ∧ s-1075 < 128 ∧
    p * 2^(1075 - s) < 2^128 ∧ d * 2^(s - 1075) < 2^128 := by
  have bp : bits p = p.log2 + 1 := ite_eq_right (Nat.ne_of_gt hp)
  have bd : bits d = d.log2 + 1 := ite_eq_right (Nat.ne_of_gt hd)
  dsimp only [shift]
  exact ⟨by omega,by omega,by omega,shifted_lt (by omega),shifted_lt (by omega)⟩

/-- Set a sticky bit precisely when at least one discarded bit is nonzero. -/
def significant (p pb : Nat) : Chunk :=
  if pb ≤ 55 then ⟨p <<< (55-pb),false⟩
  else ⟨p >>> (pb-55),decide (p % 2^(pb-55) ≠ 0)⟩

theorem integer_eq {p : Nat} (hp : 0 < p) :
    significant p (bits p) = quotient p 1 (shift p 1) := by
  have b : shift p 1 = bits p + 1020 := by
    simp only [shift,show Nat.log2 1 = 0 by rfl,bits,ite_eq_right (Nat.ne_of_gt hp)]
    omega
  rw [b,quotient,significant]
  split
  · rw [ite_eq_left (by omega),show 1075 - (bits p + 1020) = 55 - bits p by omega]
    simp [divide,Nat.shiftLeft_eq,Nat.mod_one]
  · rw [ite_eq_right (by omega),show bits p + 1020 - 1075 = bits p - 55 by omega]
    simp [divide,Nat.shiftRight_eq_div_pow]

theorem int_bounds {p : Nat} (hp : 0 < p) :
    55 - bits p < 64 ∧ p * 2^(55-bits p) < 2^(max 55 (bits p)) ∧
    (bits p ≤ 64 → bits p-55 < 64) ∧
    (1026 ≤ bits p ↔ 2046 ≤ shift p 1) := by
  have bp : bits p = p.log2 + 1 := ite_eq_right (Nat.ne_of_gt hp)
  simp only [shift,show Nat.log2 1 = 0 by rfl]
  exact ⟨by omega,shifted_lt (by omega),by omega,by omega⟩

theorem leading_word (p d : Nat) (hd : 0 < d) :
    (quotient p d (shift p d)).leading < 2^55 := fits p d hd

theorem lane_bounds {s q r : Nat} (hs : s ≤ 2046) (hq : q < 2^55)
    (hr : r = 1 ∨ r = 2) :
    0 < 2*r ∧ 2*r ≤ 4 ∧ s*hidden + q/(2*r) + 1 < 2^64 := by
  unfold hidden
  rcases hr with rfl|rfl <;> omega

theorem signed_word (negative : Bool) {x : Nat} (hx : x ≤ finiteLimit) :
    (if negative then 2^63 else 0) + x < 2^64 := by
  unfold finiteLimit at hx
  split <;> omega

end Yulang.Binary64Bands
