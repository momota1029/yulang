import Yulang.Binary64Bands

/-!
# The scale of one binary64 quotient

Start with the exact magnitude p/d. Choose a band just from the bit
lengths. The ratio in the new band is always below 4·2^52. Away from
zero it is at least 2^52, so one spare exponent and one rounding bit
suffice. Divide once, with the common power of two already removed.
-/
namespace Yulang.Binary64Bands

set_option exponentiation.threshold 2100

open Binary64Rounding

def units (p : Nat) := p * 2^1074

def shift (p d : Nat) := p.log2 + 1021 - d.log2

def scale (d s : Nat) := d * 2^s

theorem scale_pos {d : Nat} (hd : 0 < d) (s : Nat) : 0 < scale d s :=
  Nat.mul_pos hd (Nat.pow_pos (by decide))

theorem high (p d : Nat) (hd : 0 < d) :
    units p < (4 * hidden) * scale d (shift p d) := by
  have bound : p.log2 + 1 + 1074 ≤ 54 + (d.log2 + shift p d) := by unfold shift; omega
  calc
    units p < 2^(p.log2+1) * 2^1074 := Nat.mul_lt_mul_of_pos_right
      Nat.lt_log2_self (Nat.pow_pos (by decide))
    _ = 2^(p.log2 + 1 + 1074) := (Nat.pow_add _ _ _).symm
    _ ≤ 2^(54 + (d.log2 + shift p d)) := Nat.pow_le_pow_right (by decide) bound
    _ = 4*hidden * (2^d.log2 * 2^shift p d) := by
      rw [Nat.pow_add, Nat.pow_add _ d.log2]; rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.log2_self_le (Nat.ne_of_gt hd)))

theorem low (p d : Nat) (hp : 0 < p) (lift : 0 < shift p d) :
    hidden * scale d (shift p d) ≤ units p := by
  have bound : 52 + ((d.log2 + 1) + shift p d) ≤ p.log2 + 1074 := by
    unfold shift at *
    omega
  calc
    hidden * scale d (shift p d) ≤ hidden * (2^(d.log2 + 1) * 2^shift p d) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_log2_self))
    _ = 2^(52 + ((d.log2 + 1) + shift p d)) := by
      rw [Nat.pow_add _ 52, Nat.pow_add _ (d.log2 + 1)]
    _ ≤ 2^(p.log2 + 1074) := Nat.pow_le_pow_right (by decide) bound
    _ ≤ units p := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul_right _ (Nat.log2_self_le (Nat.ne_of_gt hp))

theorem huge {p d : Nat} (hp : 0 < p) (hd : 0 < d) (h : 2046 ≤ shift p d) :
    reference (units p) d = finiteLimit := by
  apply sentinel _ _ hd
  calc
    grid d finiteLimit = hidden * scale d 2046 := by
      rw [grid,show magnitude finiteLimit = hidden * 2^2046 from
        band 2046 hidden (Or.inr (Nat.le_refl _)) (by decide),scale]
      ac_rfl
    _ ≤ hidden * scale d (shift p d) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h))
    _ ≤ _ := low _ _ hp (by omega)

structure Chunk where
  leading : Nat
  sticky : Bool
  deriving DecidableEq,Repr

def divide (a b : Nat) : Chunk := ⟨a / b, decide (a % b ≠ 0)⟩

def quotient (p d s : Nat) : Chunk :=
  if s ≤ 1075 then divide (p * 2^(1075 - s)) d
  else divide p (d * 2^(s - 1075))

theorem cancel (a b k : Nat) (pos : 0 < k) : divide (a*k) (b*k) = divide a b := by
  rw [divide,divide,Nat.mul_div_mul_right _ _ pos,
    Nat.mul_comm a k,Nat.mul_comm b k,Nat.mul_mod_mul_left]
  simp [Nat.mul_eq_zero, Nat.ne_of_gt pos]

theorem quotient_eq (p d s : Nat) :
    quotient p d s = divide (2 * units p) (scale d s) := by
  have twice : 2 * units p = p * 2^1075 := by
    rw [units,show (2:Nat)^1075 = 2 * 2^1074 from Nat.pow_succ'];ac_rfl
  rw [quotient,twice,scale]
  split
  · rw [←cancel (p * 2^(1075-s)) d (2^s) (Nat.pow_pos (by decide)),Nat.mul_assoc,
        ←Nat.pow_add,show 1075-s+s=1075 by omega]
  · rw [←cancel p (d * 2^(s-1075)) (2^1075) (Nat.pow_pos (by decide)),
        Nat.mul_assoc,←Nat.pow_add,show s-1075+1075=s by omega]

theorem fits (p d : Nat) (hd : 0 < d) :
    (quotient p d (shift p d)).leading < 2^55 := by
  rw [quotient_eq,divide]
  apply (Nat.div_lt_iff_lt_mul (scale_pos hd _)).mpr
  have h := high p d hd
  unfold hidden at h
  omega

end Yulang.Binary64Bands
