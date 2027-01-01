import Std

/-! Recover a coordinate whose second differences form a geometric sequence.
    A monic recurrence shared by all coordinates gives a finite test. -/
namespace ScalarTrend

abbrev Seq := Nat → Int

def eval (y : Seq) (k : Nat) : List Int → Int
  | [] => 0
  | a :: p => a * y k + eval y (k+1) p

private theorem evalNext (y : Seq) (r : Int) (p : List Int) (k : Nat)
    (h : ∀ i, k ≤ i → i < k + p.length → y (i+1) = r * y i) :
    eval y (k+1) p = r * eval y k p := by
  induction p generalizing k with
  | nil => simp [eval]
  | cons a p ih =>
    simp only [List.length_cons] at h
    rw [eval, eval, h k (by omega) (by omega),
        ih (k+1) (by intro i lo hi; exact h i (by omega) (by omega)),
        Int.mul_add, ← Int.mul_assoc, Int.mul_comm a r, Int.mul_assoc]

/-- Checking the first d adjacent pairs suffices for a recurrence of order d. -/
theorem geometric (y : Seq) (r : Int) (p : List Int)
    (recurrence : ∀ k, y (k+p.length) = eval y k p)
    (initial : ∀ i, i < p.length → y (i+1) = r * y i) (n : Nat) :
    y (n+1) = r * y n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases short : n < p.length
    · exact initial n short
    let k := n - p.length
    have hn : k + p.length = n := by unfold k; omega
    rw [← hn, show k + p.length + 1 = k+1 + p.length by omega,
        recurrence, recurrence]
    exact evalNext y r p k (fun i _ hi => ih i (by omega))

def delta (x : Seq) : Seq := fun k => x (k+1) - x k

def series (r : Int) : Seq
  | 0 => 0
  | k+1 => series r k + r^k

def weight (r : Int) : Seq
  | 0 => 0
  | k+1 => weight r k + series r k

/-- Both exact divisions use the same integral weight, including at n = 0. -/
theorem unit (n : Nat) : weight 1 n * 2 = n * ((n : Int)-1) := by
  have sum (k : Nat) : series 1 k = k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [series, ih, Int.one_pow]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [weight, sum n, Int.natCast_succ]
    grind

theorem scaled (r : Int) (n : Nat) :
    weight r n * (r-1)^2 = r^n - 1 - n*(r-1) := by
  have sum (k : Nat) : series r k * (r-1) = r^k - 1 := by
    induction k with
    | zero => simp [series]
    | succ k ih =>
      rw [series, Int.add_mul, ih, Int.pow_succ]
      grind
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [weight, Int.add_mul, ih, Int.natCast_succ, Int.pow_succ r n,
        show (r-1)^2 = (r-1)*(r-1) by grind, ← Int.mul_assoc, sum]
    grind

def coefficient (r : Int) (n : Nat) : Int :=
  if r = 1 then (n * ((n : Int)-1)).tdiv 2
  else (r^n - 1 - n*(r-1)).tdiv ((r-1)^2)

theorem exactWeight (r : Int) (n : Nat) : coefficient r n = weight r n := by
  unfold coefficient
  split
  · subst r
    rw [← unit, Int.mul_tdiv_cancel _ (by decide)]
  · rename_i ne
    have h : r-1 ≠ 0 := by omega
    rw [← scaled, Int.mul_tdiv_cancel _ (Int.pow_ne_zero h)]

theorem recover (x : Seq) (r : Int)
    (h : ∀ k, delta (delta x) (k+1) = r * delta (delta x) k) (n : Nat) :
    x n = x 0 + n*(x 1 - x 0) + delta (delta x) 0 * coefficient r n := by
  have term (k : Nat) : delta (delta x) k = delta (delta x) 0 * r^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [h k, ih, Int.pow_succ, Int.mul_comm r, Int.mul_assoc]
  have first (k : Nat) : delta x k = x 1 - x 0 + delta (delta x) 0 * series r k := by
    induction k with
    | zero => simp [series, delta]
    | succ k ih =>
      have hk := term k
      change delta x (k+1) - delta x k = _ at hk
      rw [series, Int.mul_add]
      omega
  rw [exactWeight]
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    have hn := first n
    change x (n+1) - x n = _ at hn
    rw [weight, Int.mul_add, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

#print axioms geometric
#print axioms unit
#print axioms scaled
#print axioms exactWeight
#print axioms recover

end ScalarTrend
