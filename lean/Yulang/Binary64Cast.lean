import Yulang.Binary64Guard

/-!
# One division gives the same 64-bit word as the reference conversion

`convert_eq` includes signed zero, subnormals, carries between
exponents and runtime overflow. `quotient` receives one of two shifts
bounded by 1075 and returns at most 55 significant bits and one Boolean.
Integer division below `finish` is only by 2 or 4.
-/
namespace Yulang.Binary64Bands

open Binary64Rounding

def pick (s : Nat) (c : Chunk) : Nat :=
  if c.leading < 4 * hidden then finish s 1 c else finish (s+1) 2 c

def unsigned (p d : Nat) :=
  if p = 0 then 0 else
    let s := shift p d
    if 2046 ≤ s then finiteLimit else pick s (quotient p d s)

def encode (negative : Bool) (p d : Nat) : Nat :=
  (if negative then 2^63 else 0) + unsigned p d

theorem bounded {p d : Nat} (hp : 0 < p) (hd : 0 < d) :
    let s := shift p d
    let q := (quotient p d s).leading
    (s = 0 ∨ 2 * hidden ≤ q) ∧ q < 8 * hidden := by
  refine ⟨?_,fits p d hd⟩
  by_cases z : shift p d = 0
  · exact .inl z
  right
  rw [quotient_eq]
  apply (Nat.le_div_iff_mul_le (scale_pos hd _)).mpr
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (low _ _ hp (Nat.pos_of_ne_zero z))

theorem pick_eq {p d : Nat} (hp : 0 < p) (hd : 0 < d) :
    pick (shift p d) (quotient p d (shift p d)) = reference (units p) d := by
  have bounds := bounded hp hd
  dsimp only at bounds
  rw [quotient_eq] at bounds
  rw [pick,quotient_eq]
  split
  · exact nearest_eq _ _ _ _ 1 (scale_pos hd _) hd (.inl rfl)
      (Nat.mul_one _) (by unfold hidden at *; omega) (by unfold hidden at *; omega)
  · apply nearest_eq _ _ _ _ 2 (scale_pos hd _) hd (.inr rfl)
    · rw [scale,scale,Nat.pow_succ,Nat.mul_assoc]
    · right; unfold hidden at *; omega
    · unfold hidden at *; omega

theorem zero {d : Nat} (hd : 0 < d) : reference 0 d = 0 := by
  have h : 0 < grid d (0+1) := by
    have := weighted_strict d hd 0 1 (by decide)
    simpa [grid,show magnitude 0 = 0 by rfl] using this
  rw [from_bracket 0 d 0 hd (by simp [grid,magnitude]) h,nearest]
  simp [distance,grid,show magnitude 0 = 0 by rfl,show magnitude (0+1) = 1 by rfl,hd]

set_option exponentiation.threshold 1074 in
theorem unsigned_eq (p d : Nat) (hd : 0 < d) :
    unsigned p d = reference (units p) d := by
  rw [unsigned]
  by_cases h : p = 0
  · subst p
    simp [units,zero hd]
  rw [ite_eq_right h]
  dsimp only
  split
  · exact (huge (Nat.pos_of_ne_zero h) hd ‹_›).symm
  · exact pick_eq (Nat.pos_of_ne_zero h) hd

theorem encode_eq (negative : Bool) (p d : Nat) (hd : 0 < d) :
    encode negative p d =
      (Binary64.toWord (Fresh.Number.binary64 negative (units p) d hd)).val := by
  rw [toWord,encode,unsigned_eq _ _ hd]

def convert (q : Rat) := encode (decide (q.num < 0)) q.num.natAbs q.den

theorem convert_eq (q : Rat) : convert q = (Binary64.toWord (Fresh.Number.toFloat q)).val :=
  encode_eq _ _ _ (Nat.pos_of_ne_zero q.den_nz)

theorem integer (n : Int) :
    encode (decide (n < 0)) n.natAbs 1 =
      (Binary64.toWord (Fresh.Number.toFloat (Rat.ofInt n))).val := convert_eq (Rat.ofInt n)

end Yulang.Binary64Bands
