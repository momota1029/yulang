import Yulang.RegisterLoops

namespace DivisiblePath
open Yulang.RegisterLoops

-- RemainderTest.raw gives the divisibility premise on the true edge.
-- A different dividend has no such premise.
theorem quotient (x d q r : Int64) (width shift : Nat) (small : shift ≤ width)
    (divisor : d.toInt = (2 : Int)^shift)
    (exact : ((2 ^ width : Nat) : Int) ∣ x.toInt)
    (ok : checked x d = some (q,r)) :
    (x.toBitVec.sshiftRight shift).toInt = q.toInt := by
  have h : ((2 ^ shift : Nat) : Int) ∣ x.toInt :=
    Int.dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 small)) exact
  have divides : d.toInt ∣ x.toInt := by
    rw [divisor]
    simpa using h
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, Int64.toInt_toBitVec,
      (division x d q r ok).2.1, Int.tdiv_eq_ediv_of_dvd divides, divisor]
  simp

#print axioms quotient
end DivisiblePath
