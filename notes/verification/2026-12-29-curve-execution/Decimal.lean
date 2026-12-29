/-! Exact fractional digits of r / 2^(k+m), as in Fresh.Number.showFloat.
    After emitting m digits the new remainder has just k fractional bits. -/
namespace ExactFraction

theorem split (r k m : Nat) :
    r * 5^(k+m) =
      (r * 5^m / 2^k) * 10^k + (r * 5^m % 2^k) * 5^k := by
  conv => lhs; rw [Nat.add_comm, Nat.pow_add, ← Nat.mul_assoc]
  rw [show (10 : Nat) = 2 * 5 from rfl, Nat.mul_pow]
  conv => rhs; rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.mul_comm _ (2^k), Nat.add_comm, Nat.mod_add_div]

theorem bounds {r k m : Nat} (h : r < 2^(k+m)) :
    r * 5^m / 2^k < 10^m ∧ r * 5^m % 2^k < 2^k := by
  have pos := Nat.pow_pos (by decide : 0 < 2) (n := k)
  constructor
  · rw [Nat.div_lt_iff_lt_mul pos]
    apply Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (by decide)))
    rw [Nat.pow_add, show (10 : Nat) = 2 * 5 from rfl, Nat.mul_pow]
    ac_rfl
  · exact Nat.mod_lt _ pos

theorem product_fits {r : Nat} (h : r < 2^63) : r * 5^19 < 2^128 := by
  exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right h (by decide : 0 < 5^19)) (by decide)

theorem last_fits {r k : Nat} (h : r < 2^k) (le : k ≤ 19) : r * 5^k < 2^64 := by
  have bound := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (by decide : 0 < 5) (n := k))
  rw [← Nat.mul_pow] at bound
  exact Nat.lt_trans (Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) le)) (by decide)

#print axioms split
#print axioms bounds
#print axioms product_fits
#print axioms last_fits
end ExactFraction
