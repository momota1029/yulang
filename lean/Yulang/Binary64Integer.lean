import Yulang.Binary64Instructions

/-!
# Specializing the division-free path

For denominator one the quotient always uses the high lane. At most
53 bits need no rounding at all. When a big integer has more than
one limb, two leading limbs suffice for the quotient. The sticky bit
still examines *all* the discarded bits via the trailing-zero count.
-/
namespace Yulang.Binary64Bands.Plan.Integer

open Binary64Rounding

def drop (b : Nat) := ((b-65)/64)*64

theorem discarded {b : Nat} (hb : 64 < b) :
    drop b % 64 = 0 ∧ drop b + 64 < b ∧ b ≤ drop b + 128 ∧
      b - 55 - drop b < 128 ∧ drop b ≤ b-55 := by
  unfold drop; omega

theorem top {p : Nat} (hp : 64 < bits p) :
    p >>> drop (bits p) < 2^128 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← Nat.pow_add]
  exact Nat.lt_of_lt_of_le (fits_bits p) (Nat.pow_le_pow_right (by decide)
    (by have := discarded hp; omega))

/-- The two most significant radix-2^64 digits, highest first. -/
def pair (p off : Nat) :=
  (p >>> (off+64)) * 2^64 + (p >>> off) % 2^64

theorem pair_eq (p off : Nat) : pair p off = p >>> off := by
  rw [pair,Nat.shiftRight_add,Nat.shiftRight_eq_div_pow (p >>> off),Nat.mul_comm,
    Nat.div_add_mod]

theorem two_limbs {p : Nat} (hp : 64 < bits p) :
    let off := drop (bits p)
    let hi := pair p off
    hi < 2^128 ∧ hi >>> (bits p - 55 - off) = p >>> (bits p-55) := by
  dsimp only
  rw [pair_eq,← Nat.shiftRight_add,Nat.add_sub_of_le (discarded hp).2.2.2.2]
  exact ⟨top hp,rfl⟩

theorem high_lane {p : Nat} (hp : 0 < p) :
    4*hidden ≤ (significant p (bits p)).leading := by
  have bp : bits p = p.log2 + 1 := ite_eq_right (Nat.ne_of_gt hp)
  have high := Nat.log2_self_le (Nat.ne_of_gt hp)
  rw [significant]
  split
  · rw [Nat.shiftLeft_eq]
    exact Nat.le_trans
      (show 4*hidden ≤ 2^p.log2*2^(55-bits p) by
        rw [← Nat.pow_add,show p.log2 + (55-bits p) = 54 by omega]; exact Nat.le_refl _)
      (Nat.mul_le_mul_right _ high)
  · dsimp only
    rw [Nat.shiftRight_eq_div_pow]
    apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
    rw [show 4*hidden = 2^54 by rfl,← Nat.pow_add,show 54 + (bits p-55) = p.log2 by omega]
    exact high

def direct (p b : Nat) := (b+1021)*hidden + (p <<< (53-b))

theorem direct_eq {p : Nat} (hp : 0 < p) (small : bits p ≤ 53) :
    direct p (bits p) =
      finish (bits p+1021) 2 (significant p (bits p)) := by
  have leading : p * 2^(53-bits p) < 2^53 := shifted_lt (by omega)
  have exponent : 55-bits p = 53-bits p+2 := by omega
  simp only [direct,finish,significant,ite_eq_left (show bits p ≤ 55 by omega),
    Nat.shiftLeft_eq,exponent,Nat.pow_add,← Nat.mul_assoc,Chunk.keep]
  have bp : bits p = p.log2 + 1 := ite_eq_right (Nat.ne_of_gt hp)
  unfold hidden finiteLimit
  simp only [show 2^2 = 4 by rfl,show 2*2 = 4 by rfl,Nat.mul_div_cancel _ (by decide : 0 < 4),
    Nat.mul_mod_left,decide_eq_true_eq]
  split <;> omega

def fast (p : Nat) :=
  let b := bits p
  if b = 0 then 0 else if 1026 ≤ b then finiteLimit
  else if b ≤ 53 then direct p b else finish (b+1021) 2 (significant p b)

theorem fast_eq (p : Nat) : fast p = unsigned p 1 := by
  by_cases z : p = 0
  · subst p; rfl
  have hp := Nat.pos_of_ne_zero z
  have nz : bits p ≠ 0 := by simp [bits,z]
  have hs : shift p 1 = bits p + 1020 := by
    simp only [shift,show Nat.log2 1 = 0 by rfl,bits,ite_eq_right z]
    omega
  simp only [fast,unsigned,ite_eq_right nz,ite_eq_right z,← (int_bounds hp).2.2.2]
  split
  · rfl
  rw [← integer_eq hp,pick,ite_eq_right (Nat.not_lt.mpr (high_lane hp)),hs,
    Nat.add_assoc]
  split
  · exact direct_eq hp ‹_›
  · rfl

def computeInt (negative : Bool) (p : Nat) : Nat :=
  interpret.signed negative (fast p)

theorem computeInt_eq (negative : Bool) (p : Nat) :
    computeInt negative p = compute negative p 1 := by
  rw [compute_eq,word,run_eq _ _ (by decide),computeInt,fast_eq]
  rfl

theorem int_exact (n : Int) :
    computeInt (decide (n < 0)) n.natAbs =
      (Binary64.toWord (Fresh.Number.toFloat (Rat.ofInt n))).val := by
  rw [computeInt_eq,compute_eq,word,run_eq _ _ (by decide)]
  exact integer n

theorem whole_exact {p : Nat} (hp : 0 < p) (h : bits p < 1026) :
    fast p = emittedPath p 1 (clipped (bits p) 1) .whole := by
  have hlo : shift p 1 < 2046 := by have := int_bounds hp; omega
  have b : bits 1 = 1 := rfl
  have hs := clipped_eq hp (d := 1) (by decide)
  rw [b,Nat.min_eq_left (by omega)] at hs
  rw [fast_eq,unsigned,ite_eq_right (Nat.ne_of_gt hp)]
  dsimp only
  rw [ite_eq_right (by omega),←integer_eq hp,hs,emittedPath,emittedPath.output,run_eq_pick]

theorem direct_bounds {p : Nat} (h : bits p ≤ 53) :
    53 - bits p < 64 ∧ p <<< (53-bits p) < 2^53 ∧ direct p (bits p) < 2^63 := by
  have lt : p * 2^(53-bits p) < 2^53 := shifted_lt (by omega)
  simp only [direct,hidden,Nat.shiftLeft_eq]
  omega

theorem limb_cut {p : Nat} (lo : 55 < bits p) (hi : bits p ≤ 64) :
    let k := bits p - 55
    k ≤ 9 ∧ 0 < k ∧
    significant p (bits p) = ⟨p >>> k,decide (p &&& (2^k-1) ≠ 0)⟩ := by
  dsimp only
  exact ⟨by omega,by omega,by
    rw [significant,ite_eq_right (by omega),Nat.and_two_pow_sub_one_eq_mod]⟩

end Yulang.Binary64Bands.Plan.Integer
