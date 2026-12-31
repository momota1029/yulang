import Std

/-!
The cursor stores the Euclidean residue of the current numerator. Its
increment is also reduced once. The signed output follows the convention
of division toward zero. The producer checks the numerator progression
and rejects exceptional divisions before this arithmetic is used.
-/
namespace Yulang.PairResidue

theorem bounds (x step : Int) {m : Int} (pos : 0 < m) (size : m ≤ 2^63) :
    let s := x % m + step % m
    0 ≤ s ∧ s < 2*m ∧ s < 2^64 := by
  have lo := Int.emod_nonneg x (Int.ne_of_gt pos)
  have hi := Int.emod_lt_of_pos x pos
  have lo' := Int.emod_nonneg step (Int.ne_of_gt pos)
  have hi' := Int.emod_lt_of_pos step pos
  dsimp
  omega

theorem advance (x step : Int) {m : Int} (pos : 0 < m) (size : m ≤ 2^63) :
    let s := x % m + step % m
    (if s < m then s else s - m) = (x + step) % m := by
  obtain ⟨lo, hi, _⟩ := bounds x step pos size
  dsimp
  rw [Int.add_emod]
  split
  · exact (Int.emod_eq_of_lt lo (by assumption)).symm
  · rw [← Int.sub_emod_right (x % m + step % m) m]
    exact (Int.emod_eq_of_lt (by omega) (by omega)).symm

theorem signed (x d : Int) :
    let m : Int := d.natAbs
    let r := x % m
    (if x < 0 ∧ r ≠ 0 then r - m else r) = Int.tmod x d := by
  have residue : x % d = x % (d.natAbs : Int) := by
    rcases Int.natAbs_eq d with h | h
    · exact congrArg (fun k => x % k) h
    · exact (congrArg (fun k => x % k) h).trans (Int.emod_neg _ _)
  dsimp
  simp only [Int.tmod_eq_emod, Int.dvd_iff_emod_eq_zero, residue]
  split <;> split <;> omega

#print axioms bounds
#print axioms advance
#print axioms signed

end Yulang.PairResidue
