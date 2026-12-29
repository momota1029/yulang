import Std

namespace StridedWrites

-- A valid slice index fits a signed word. Endpoints are required only
-- on a non-empty range. Negative strides run in the opposite direction.
theorem endpoints (start item last stride len : Int)
    (lo : start ≤ item) (hi : item ≤ last)
    (a : 0 ≤ start * stride ∧ start * stride < len)
    (b : 0 ≤ last * stride ∧ last * stride < len)
    (size : len ≤ 2^63) :
    0 ≤ item * stride ∧ item * stride < len ∧ item * stride ≤ 2^63 - 1 := by
  by_cases sign : 0 ≤ stride
  · have := Int.mul_le_mul_of_nonneg_right lo sign
    have := Int.mul_le_mul_of_nonneg_right hi sign
    omega
  · have neg : stride ≤ 0 := by omega
    have := Int.mul_le_mul_of_nonpos_right lo neg
    have := Int.mul_le_mul_of_nonpos_right hi neg
    omega

def direct (stride value : Int) (xs : List Int) : Int → Nat → List Int
  | _, 0 => xs
  | i, n+1 => direct stride value (xs.set (i * stride).toNat value) (i+1) n

def stepped (stride value : Int) (xs : List Int) : Int → Nat → List Int
  | _, 0 => xs
  | pos, n+1 => stepped stride value (xs.set pos.toNat value) (pos + stride) n

theorem commit (xs : List Int) (i stride value : Int) (n : Nat) :
    stepped stride value xs (i * stride) n = direct stride value xs i n := by
  induction n generalizing xs i with
  | zero => rfl
  | succ n ih =>
    rw [stepped, direct, ← ih, Int.add_mul, Int.one_mul]

theorem empty (xs : List Int) (stride pos value : Int) :
    stepped stride value xs pos 0 = xs := rfl

#print axioms endpoints
#print axioms commit
#print axioms empty

end StridedWrites
