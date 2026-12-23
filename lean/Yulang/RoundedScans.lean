import Yulang.RegisterCalls

/-!
# Ordered additions in one binary64 exponent interval

Coordinates of the running sum count ticks. The input and the low
component use a finer integer unit. One tick is `u` of these units.
We model the strict interior of a rounding cell. A midpoint, a change
of spacing or a non-finite argument requires another evaluation.

The connection to binary64 instructions, exact representability of the
low additions, and the range test in the implementation are assumptions
outside this model.
-/
namespace Yulang.RoundedScans

structure Term where
  input : Int
  ticks : Int

def remainder (u : Int) (v : Term) : Int := v.input - v.ticks * u

def Inside (u x k : Int) : Prop :=
  -u < 2 * (x - k * u) ∧ 2 * (x - k * u) < u

theorem unique {u x k j : Int} (hu : 0 < u)
    (hk : Inside u x k) (hj : Inside u x j) : k = j := by
  have sep : ∀ a b : Int, a < b → a * u + u ≤ b * u := by
    intro a b h
    have aux := Int.mul_le_mul_of_nonneg_right (show a + 1 ≤ b by omega) (Int.le_of_lt hu)
    simpa only [Int.add_mul, Int.one_mul] using aux
  unfold Inside at *
  rcases Int.lt_trichotomy k j with h | h | h
  · have := sep k j h
    omega
  · exact h
  · have := sep j k h
    omega

-- Translating by an integral number of ticks preserves the strict
-- cell. At a tie the parity of the translated coordinate can matter.
theorem translate (s u x k : Int) (h : Inside u x k) :
    Inside u (s * u + x) (s + k) := by
  unfold Inside at *
  rw [Int.add_mul]
  omega

-- The target step rounds the new high component, then evaluates the
-- low component using the old and new high components in source order.
def step (u : Int) (round : Int → Int) (state : Int × Int) (x : Int) : Int × Int :=
  let next := round (state.1 * u + x)
  (next, state.2 + ((state.1 - next) * u + x))

def distance (xs : List Term) : Int :=
  (xs.map (fun v => (v.ticks.natAbs : Int))).sum

def Valid (lo hi u : Int) (round : Int → Int) : Prop :=
  ∀ z j, lo < j → j < hi → Inside u z j → round z = j

private theorem nonnegative (xs : List Term) : 0 ≤ distance xs := by
  induction xs with
  | nil => simp [distance]
  | cons x xs ih =>
    change 0 ≤ (x.ticks.natAbs : Int) + distance xs
    omega

-- No second reduction is needed to bound all prefixes of a
-- one-sided column. The residuals can still have either sign.
theorem oneSided (u : Int) (hu : 0 < u) (xs : List Term)
    (terms : ∀ x ∈ xs, Inside u x.input x.ticks)
    (sign : (∀ x ∈ xs, 0 ≤ x.input) ∨ (∀ x ∈ xs, x.input ≤ 0)) :
    distance xs = ((xs.map Term.ticks).sum.natAbs : Int) := by
  have aux : ((∀ x ∈ xs, 0 ≤ x.input) → distance xs = (xs.map Term.ticks).sum) ∧
      ((∀ x ∈ xs, x.input ≤ 0) → distance xs = -(xs.map Term.ticks).sum) := by
    clear sign
    induction xs with
    | nil => simp [distance]
    | cons x xs ih =>
      have h := terms x (by simp)
      unfold Inside at h
      specialize ih (fun y hy => terms y (List.mem_cons_of_mem x hy))
      change ((_ → (x.ticks.natAbs : Int) + distance xs = x.ticks + (xs.map Term.ticks).sum) ∧
        (_ → (x.ticks.natAbs : Int) + distance xs = -(x.ticks + (xs.map Term.ticks).sum)))
      constructor
      · intro pos
        have hx := pos x (by simp)
        have rest := ih.1 (fun y hy => pos y (List.mem_cons_of_mem x hy))
        have : 0 ≤ x.ticks := by
          apply Classical.byContradiction
          intro bad
          have prod := Int.mul_le_mul_of_nonneg_right (show x.ticks ≤ -1 by omega) (Int.le_of_lt hu)
          rw [Int.neg_mul, Int.one_mul] at prod
          omega
        omega
      · intro neg
        have hx := neg x (by simp)
        have rest := ih.2 (fun y hy => neg y (List.mem_cons_of_mem x hy))
        have : x.ticks ≤ 0 := by
          apply Classical.byContradiction
          intro bad
          have prod := Int.mul_le_mul_of_nonneg_right (show 1 ≤ x.ticks by omega) (Int.le_of_lt hu)
          rw [Int.one_mul] at prod
          omega
        omega
  have := nonnegative xs
  rcases sign with h | h
  · have := aux.1 h
    omega
  · have := aux.2 h
    omega

-- Apply to each sequential prefix or to any selection of at most n
-- remainders in a lane. The bound is measured in the chosen low unit.
theorem lowFits (u limit c : Int) (n : Nat) (hu : 0 < u)
    (room : 2 * (c.natAbs : Int) + n * u < 2 * limit)
    (xs : List Term) (len : xs.length ≤ n)
    (terms : ∀ x ∈ xs, Inside u x.input x.ticks) :
    ((c + (xs.map (remainder u)).sum).natAbs : Int) < limit := by
  have upper := Int.mul_le_mul_of_nonneg_right
    (show (xs.length : Int) ≤ n by omega) (Int.le_of_lt hu)
  have bound : 2 * ((xs.map (remainder u)).sum.natAbs : Int) ≤ xs.length * u := by
    clear len upper
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have h := terms x (by simp)
      specialize ih (fun y hy => terms y (List.mem_cons_of_mem x hy))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_succ, Int.add_mul,
        Int.one_mul]
      have : -u < 2 * remainder u x ∧ 2 * remainder u x < u := h
      omega
  omega

theorem block (lo hi u : Int) (round : Int → Int) (valid : Valid lo hi u round)
    (xs : List Term) (terms : ∀ x ∈ xs, Inside u x.input x.ticks)
    (s c : Int) (left : lo < s - distance xs) (right : s + distance xs < hi) :
    (xs.map Term.input).foldl (step u round) (s, c) =
      (s + (xs.map Term.ticks).sum, c + (xs.map (remainder u)).sum) := by
  induction xs generalizing s c with
  | nil => simp
  | cons x xs ih =>
    change lo < s - ((x.ticks.natAbs : Int) + distance xs) at left
    change s + ((x.ticks.natAbs : Int) + distance xs) < hi at right
    have nonneg := nonnegative xs
    have rounded := valid _ _ (by omega : lo < s + x.ticks) (by omega)
      (translate s u x.input x.ticks (terms x (by simp)))
    have first : step u round (s, c) x.input = (s + x.ticks, c + remainder u x) := by
      simp only [step, rounded, remainder, Prod.mk.injEq, true_and]
      rw [Int.sub_mul, Int.add_mul]
      omega
    simp only [List.map_cons, List.foldl_cons, first, List.sum_cons]
    rw [ih (fun y hy => terms y (List.mem_cons_of_mem x hy)) _ _ (by omega) (by omega)]
    simp only [Int.add_assoc]

private theorem fold_eq (xs : List Int) (start : Int) :
    xs.foldl (· + ·) start = start + xs.sum := by
  induction xs generalizing start <;> simp [*, Int.add_assoc]

-- Both accumulators can now use rotating lanes. No reassociation of
-- operations on a rounded accumulator is assumed.
theorem lanes (lo hi u : Int) (round : Int → Int) (valid : Valid lo hi u round)
    (xs : List Term) (terms : ∀ x ∈ xs, Inside u x.input x.ticks)
    (s c : Int) (left : lo < s - distance xs) (right : s + distance xs < hi)
    (a b : List Int) (ha : a.sum = 0) (hb : b.sum = 0) :
    (xs.map Term.input).foldl (step u round) (s, c) =
      (s + ((xs.map Term.ticks).foldl RegisterCalls.addLane a).sum,
       c + ((xs.map (remainder u)).foldl RegisterCalls.addLane b).sum) := by
  rw [block lo hi u round valid xs terms s c left right]
  simp only [RegisterCalls.lane_sum, ha, hb, fold_eq, Int.zero_add]

end Yulang.RoundedScans
