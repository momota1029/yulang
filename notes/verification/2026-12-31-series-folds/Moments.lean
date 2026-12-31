import Std

/-!
A checked additive update over arbitrary pairs, e.g. row index and normalized
quotient. We assume the callback has this polynomial form, its per-row bounds
have been checked, and the supplied moments are the sums over exactly these
rows. Computing those sums by division, identifying the callback and the
Rust implementation lie outside the model.
-/
namespace Yulang.PairMoments

abbrev Row := Int × Int

structure Coefficients where
  c : Int
  x : Int
  y : Int
  xy : Int
  xx : Int
  yy : Int

def delta (a : Coefficients) (r : Row) : Int :=
  a.c + a.x * r.1 + a.y * r.2 + a.xy * (r.1 * r.2) +
    a.xx * (r.1 * r.1) + a.yy * (r.2 * r.2)

def step (a : Coefficients) (s : Int) (r : Row) := s + delta a r

structure Moments where
  n : Int
  x : Int
  y : Int
  xy : Int
  xx : Int
  yy : Int

def sums : List Row → Moments
  | [] => ⟨0, 0, 0, 0, 0, 0⟩
  | (x, y) :: rs =>
    let m := sums rs
    ⟨1 + m.n, x + m.x, y + m.y, x * y + m.xy, x * x + m.xx, y * y + m.yy⟩

def applySums (a : Coefficients) (s : Int) (m : Moments) : Int :=
  s + a.c * m.n + a.x * m.x + a.y * m.y + a.xy * m.xy + a.xx * m.xx + a.yy * m.yy

-- Moments depend solely on the rows. Each traversal supplies its own
-- seed and coefficients, including values from its captures.
theorem fold (rs : List Row) (a : Coefficients) (s : Int) :
    rs.foldl (step a) s = applySums a s (sums rs) := by
  induction rs generalizing s with
  | nil => simp [applySums, sums]
  | cons r rs ih =>
    obtain ⟨x, y⟩ := r
    rw [List.foldl_cons, ih]
    simp only [step, delta, applySums, sums, Int.mul_add, Int.mul_one]
    ac_rfl

-- Coefficients, moments and partial dot products may each wrap.
def word (a : Coefficients) (s : Int) (m : Moments) : Int64 :=
  let w := Int64.ofInt
  w s + w a.c * w m.n + w a.x * w m.x + w a.y * w m.y +
    w a.xy * w m.xy + w a.xx * w m.xx + w a.yy * w m.yy

theorem exactWord (rs : List Row) (a : Coefficients) (s : Int)
    (lo : -2 ^ 63 ≤ rs.foldl (step a) s) (hi : rs.foldl (step a) s < 2 ^ 63) :
    (word a s (sums rs)).toInt = rs.foldl (step a) s := by
  simp only [word, ← Int64.ofInt_mul, ← Int64.ofInt_add]
  change (Int64.ofInt (applySums a s (sums rs))).toInt = _
  rw [← fold]
  exact Int64.toInt_ofInt_of_le lo hi

theorem bound {a : Coefficients} {d : Nat} (rs : List Row) (s : Int)
    (row : ∀ r ∈ rs, (delta a r).natAbs ≤ d) :
    (rs.foldl (step a) s).natAbs ≤ s.natAbs + rs.length * d := by
  induction rs generalizing s with
  | nil => simp
  | cons r rs ih =>
    rw [List.foldl_cons, List.length_cons, Nat.succ_mul]
    have tail := ih (step a s r) (fun x h => row x (List.mem_cons_of_mem r h))
    have head := row r List.mem_cons_self
    have add : (step a s r).natAbs ≤ s.natAbs + (delta a r).natAbs :=
      Int.natAbs_add_le _ _
    omega

-- At any nonempty suffix, the incoming accumulator has been updated at
-- most n−1 times. The offset may be that row's full delta or the offset
-- of any intermediate expression still containing the accumulator.
theorem intermediate {a : Coefficients} {d peak : Nat} {s offset : Int}
    {rs pre : List Row} (shorter : pre.length < rs.length)
    (front : pre <+: rs) (row : ∀ r ∈ rs, (delta a r).natAbs ≤ d)
    (within : offset.natAbs ≤ peak)
    (guard : s.natAbs + (rs.length - 1) * d + peak < 2 ^ 63) :
    (pre.foldl (step a) s + offset).natAbs < 2 ^ 63 := by
  have acc := bound (a := a) (d := d) pre s (fun r h => row r (front.mem h))
  have le := Nat.mul_le_mul_right d (show pre.length ≤ rs.length - 1 by omega)
  have add := Int.natAbs_add_le (pre.foldl (step a) s) offset
  omega

-- The final row's update is itself covered by peak.
theorem checked {a : Coefficients} {d peak : Nat} {s : Int} {rs : List Row}
    (row : ∀ r ∈ rs, (delta a r).natAbs ≤ d) (last : d ≤ peak)
    (guard : s.natAbs + (rs.length - 1) * d + peak < 2 ^ 63) :
    (word a s (sums rs)).toInt = rs.foldl (step a) s := by
  have net := bound rs s row
  have count := Nat.mul_le_mul_right d (show rs.length ≤ (rs.length - 1) + 1 by omega)
  rw [Nat.succ_mul] at count
  exact exactWord rs a s (by omega) (by omega)

#print axioms fold
#print axioms exactWord
#print axioms bound
#print axioms intermediate
#print axioms checked

end Yulang.PairMoments
