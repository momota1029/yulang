import Yulang.RegisterCalls

/-! A fixed integer increment controlled by an independent sequence of bits. -/
namespace CountSteps

def count (rows : List Bool) := (rows.filter id).length

theorem steps (rows : List Bool) (start delta : Int) :
    rows.foldl (fun s b => if b then s + delta else s) start =
    start + (count rows : Int) * delta := by
  induction rows generalizing start with
  | nil => simp [count]
  | cons b rest ih =>
    rw [List.foldl_cons, ih]
    cases b <;> simp [count, Int.add_mul] <;> omega

/-- This covers every prefix, and the possible increment on its next row,
    even when that row would ultimately discard the increment. -/
theorem within (lo hi start delta : Int) (n k : Nat) (h : k ≤ n)
    (first : lo ≤ start ∧ start ≤ hi)
    (last : lo ≤ start + n * delta ∧ start + n * delta ≤ hi) :
    lo ≤ start + k * delta ∧ start + k * delta ≤ hi := by
  have le : (k : Int) ≤ n := by omega
  by_cases hd : 0 ≤ delta
  · have up := Int.mul_le_mul_of_nonneg_right le hd
    have base := Int.mul_nonneg (Int.natCast_nonneg k) hd
    omega
  · have dn := Int.mul_le_mul_of_nonneg_right le (show 0 ≤ -delta by omega)
    have base := Int.mul_nonneg (Int.natCast_nonneg k) (show 0 ≤ -delta by omega)
    simp only [Int.mul_neg] at dn base
    omega

#print axioms steps
#print axioms within
end CountSteps
