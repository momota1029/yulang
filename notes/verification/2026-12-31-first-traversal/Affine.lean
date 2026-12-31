import Std

/-!
Endpoint checks for one arithmetic progression in a strict integer producer.
`last` is the final index of a nonempty column. Each intermediate expression
needs its own affine description and endpoint checks, even for unused results.
The lemmas cover mathematical bounds and conversion to Int64. Recognizing the
expressions, computing the endpoints, and implementing the loop remain separate
obligations.

Run from the repository root:
```sh
cd lean
lean --trust=0 -DwarningAsError=true ../notes/verification/2026-12-31-first-traversal/Affine.lean
```
-/
namespace Yulang.AffineColumn

def Fits (x : Int) : Prop := -2 ^ 63 ≤ x ∧ x < 2 ^ 63

theorem fitsAt {first step : Int} {last i : Nat}
    (start : Fits first) (finish : Fits (first + step * last))
    (inside : i ≤ last) : Fits (first + step * i) := by
  have h := Int.ofNat_le.mpr inside
  cases Int.le_total 0 step with
  | inl pos =>
    have lo := Int.le_add_of_nonneg_right (a := first) (Int.mul_nonneg pos (Int.natCast_nonneg i))
    have hi := Int.add_le_add_left (Int.mul_le_mul_of_nonneg_left h pos) first
    exact ⟨Int.le_trans start.1 lo, Int.lt_of_le_of_lt hi finish.2⟩
  | inr neg =>
    have lo := Int.add_le_add_left (Int.mul_le_mul_of_nonpos_left neg h) first
    have hi := Int.add_le_add_left (Int.mul_nonpos_of_nonpos_of_nonneg neg (Int.natCast_nonneg i)) first
    rw [Int.add_zero] at hi
    exact ⟨Int.le_trans finish.1 lo, Int.lt_of_le_of_lt hi start.2⟩

theorem exactAt {first step : Int} {last i : Nat}
    (start : Fits first) (finish : Fits (first + step * last)) (inside : i ≤ last) :
    (Int64.ofInt (first + step * i)).toInt = first + step * i := by
  have h := fitsAt start finish inside
  exact Int64.toInt_ofInt_of_le h.1 h.2

#print axioms fitsAt
#print axioms exactAt

end Yulang.AffineColumn
