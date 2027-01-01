import Std

namespace Series

def choose : Nat → Nat → Int
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n (k+1) + choose n k

def diff (f : Nat → Int) (i : Nat) := f (i+1) - f i

def column : Nat → (Nat → Int) → Nat → Int
  | 0, f => f
  | k+1, f => column k (diff f)

def partialSum (t : Nat → Int) : Nat → Int
  | 0 => 0
  | k+1 => partialSum t k + t k

theorem zero (f : Nat → Int) (k : Nat) :
    partialSum (fun i => choose 0 i * column i f 0) (k+1) = f 0 := by
  induction k with
  | zero => simp [partialSum, choose, column]
  | succ k ih => rw [partialSum, ih]; simp [choose]

theorem pascal (f : Nat → Int) (k n : Nat) :
    partialSum (fun i => choose (n+1) i * column i f 0) (k+1) =
      partialSum (fun i => choose n i * column i f 0) (k+1) +
      partialSum (fun i => choose n i * column i (diff f) 0) k := by
  induction k with
  | zero => simp [partialSum, choose]
  | succ k ih =>
    rw [partialSum, ih]
    conv => rhs; lhs; rw [partialSum]
    conv => rhs; rhs; rw [partialSum]
    simp only [choose, column, Int.add_mul]
    omega

/-- If the kth difference vanishes along the trajectory, only k columns
    of its forward-difference table are needed, regardless of n. -/
theorem newton (k : Nat) (f : Nat → Int) (nil : ∀ i, column k f i = 0) (n : Nat) :
    partialSum (fun i => choose n i * column i f 0) k = f n := by
  induction k generalizing f n with
  | zero => simpa [partialSum, column] using (nil n).symm
  | succ k ih =>
    induction n with
    | zero => exact zero f k
    | succ n prev =>
      rw [pascal, prev, ih (diff f) nil]
      unfold diff
      omega

/-- A short run may exhaust its whole binomial sum before any column is zero. -/
theorem exactPrefix (f : Nat → Int) (n k : Nat) (h : n ≤ k) :
    partialSum (fun i => choose n i * column i f 0) (k+1) = f n := by
  induction n generalizing f k with
  | zero => exact zero f k
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [pascal, ih f _ (by omega), ih (diff f) _ (by omega)]
      unfold diff
      omega

/-- The two weights used for the final answer and intermediate bounds. -/
theorem weight (n k : Nat) :
    (k+1 : Int) * choose n (k+1) = ((n : Int) - k) * choose n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      have h := ih 0
      simp [choose] at h ⊢
      omega
    | succ k =>
      have a := ih k
      have b := ih (k+1)
      rw [choose, choose]
      simp only [Int.natCast_succ] at *
      grind

theorem lastWeight (n k : Nat) :
    (n+1 : Int) * choose n k = ((n+1 : Int) - k) * choose (n+1) k := by
  cases k with
  | zero => simp [choose]
  | succ k =>
    have a := weight n k
    rw [choose]
    simp only [Int.natCast_succ]
    grind

theorem nonneg (n k : Nat) : 0 ≤ choose n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose]
  | succ n ih =>
    cases k with
    | zero => simp [choose]
    | succ k => exact Int.add_nonneg (ih _) (ih _)

/-- Keep the initial value exact and bound the remaining contributions
    independently at the largest step. This works for a temporary too. -/
theorem envelope (t : Nat → Int) (k n m : Nat) (h : m ≤ n) :
    t 0 + partialSum (fun i => min 0 (choose n (i+1) * t (i+1))) k ≤
      partialSum (fun i => choose m i * t i) (k+1) ∧
    partialSum (fun i => choose m i * t i) (k+1) ≤
      t 0 + partialSum (fun i => max 0 (choose n (i+1) * t (i+1))) k := by
  have mono (i : Nat) : choose m i ≤ choose n i := by
    induction h with
    | refl => exact Int.le_refl _
    | @step l _ ih =>
      cases i with
      | zero => simp [choose]
      | succ i => rw [choose]; have := nonneg l i; omega
  induction k with
  | zero => simp [partialSum, choose]
  | succ k ih =>
    conv => lhs; lhs; rhs; rw [partialSum]
    conv => rhs; rhs; rhs; rw [partialSum]
    conv => lhs; rhs; rw [partialSum]
    conv => rhs; lhs; rw [partialSum]
    by_cases pos : 0 ≤ t (k+1)
    · have := Int.mul_le_mul_of_nonneg_right (mono (k+1)) pos
      have := Int.mul_nonneg (nonneg m (k+1)) pos
      omega
    · have sign : 0 ≤ -t (k+1) := by omega
      have a := Int.mul_le_mul_of_nonneg_right (mono (k+1)) sign
      have b := Int.mul_nonneg (nonneg m (k+1)) sign
      simp only [Int.mul_neg] at a b
      omega

theorem next (f : Nat → Int) (k n : Nat) :
    column (k+1) f n = column k f (n+1) - column k f n := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => exact ih (diff f)

variable {I : Type} (x : Nat → I → Int)

def delta (k n : Nat) (i : I) := column k (fun t => x t i) n

/-- Affine projections, including temporaries, use the original expression
    at order zero and just the linear part L at every positive order. -/
theorem project (P L : (I → Int) → Int)
    (split : ∀ u v, P u - P v = L (fun i => u i - v i)) (k n : Nat) :
    column (k+1) (fun t => P (x t)) n = L (delta x (k+1) n) := by
  have lin (u v : I → Int) : L u - L v = L (fun i => u i - v i) := by
    have eq (a : I → Int) : P a - P (fun _ => 0) = L a := by
      simpa using split a (fun _ => 0)
    rw [← eq u, ← eq v, ← split]
    omega
  induction k generalizing n with
  | zero => exact split (x (n+1)) (x n)
  | succ k ih =>
    rw [next, ih, ih, lin]
    exact congrArg L (funext fun i => (next (fun t => x t i) (k+1) n).symm)

variable (F A : (I → Int) → I → Int)
    (step : ∀ n, x (n+1) = F (x n))
    (affine : ∀ u v i, F u i - F v i = A (fun j => u j - v j) i)

include step affine in
theorem advance (k n : Nat) (i : I) :
    delta x (k+1) (n+1) i = A (delta x (k+1) n) i := by
  have shift (f : Nat → Int) (j : Nat) :
      column j f (n+1) = column j (fun t => f (t+1)) n := by
    induction j generalizing f with
    | zero => rfl
    | succ j ih => exact ih (diff f)
  unfold delta
  rw [shift]
  simp only [step]
  exact project x (fun v => F v i) (fun v => A v i) (fun u v => affine u v i) k n

include step affine in
theorem derivative (k : Nat) (i : I) :
    delta x (k+2) 0 i = A (delta x (k+1) 0) i - delta x (k+1) 0 i := by
  rw [← advance x F A step affine]
  exact next (fun t => x t i) (k+1) 0

include step affine in
/-- A positive-order column vanishing at the initial state keeps vanishing
    on every subsequent step. This supplies the hypothesis of newton. -/
theorem stopped (k : Nat) (nil : ∀ i, delta x (k+1) 0 i = 0) (n : Nat) (i : I) :
    delta x (k+1) n i = 0 := by
  induction n generalizing i with
  | zero => exact nil i
  | succ n ih =>
    rw [advance x F A step affine, show delta x (k+1) n = (fun _ => 0) from funext ih]
    simpa using (affine (x 0) (x 0) i).symm

include step affine in
/-- Any affine expression can be evaluated at every step from its first
    k+1 columns once the state test succeeds at order k+1. -/
theorem evaluate (P L : (I → Int) → Int)
    (split : ∀ u v, P u - P v = L (fun i => u i - v i))
    (k : Nat) (nil : ∀ i, delta x (k+1) 0 i = 0) (n : Nat) :
    partialSum (fun j => choose n j * column j (fun t => P (x t)) 0) (k+1) = P (x n) := by
  apply newton (k+1) (fun t => P (x t))
  intro m
  rw [project x P L split,
      show delta x (k+1) m = (fun _ => 0) from funext (stopped x F A step affine k nil m)]
  simpa using (split (x 0) (x 0)).symm

#print axioms newton
#print axioms exactPrefix
#print axioms weight
#print axioms lastWeight
#print axioms envelope
#print axioms project
#print axioms advance
#print axioms derivative
#print axioms stopped
#print axioms evaluate
end Series

namespace Series
/-- With a fixed trip count, a single affine step preserves dependence
    on the input index. u is the difference between adjacent inputs. -/
theorem spread {I : Type} (F A : (I → Int) → I → Int)
    (affine : ∀ x y i, F x i - F y i = A (fun j => x j - y j) i)
    (row : Nat → I → Int) (u : I → Int)
    (step : ∀ n i, row (n+1) i - row n i = u i) (n : Nat) (i : I) :
    F (row (n+1)) i - F (row n) i = A u i := by
  rw [affine, show (fun j => row (n+1) j - row n j) = u from funext (step n)]

def total (a d : Int) : Nat → Int
  | 0 => 0
  | n+1 => total a d n + (a + n * d)

theorem progression (a d : Int) (n : Nat) :
    2 * total a d (n+1) = ((n : Int) + 1) * (a + (a + n*d)) := by
  induction n with
  | zero => simp [total]; omega
  | succ n ih =>
    rw [total, Int.mul_add, ih]
    simp only [Int.natCast_succ]
    grind

theorem between (a d : Int) (n i : Nat) (h : i ≤ n) :
    min a (a + n*d) ≤ a + i*d ∧ a + i*d ≤ max a (a + n*d) := by
  have le : (i : Int) ≤ n := by omega
  by_cases pos : 0 ≤ d
  · have := Int.mul_le_mul_of_nonneg_right le pos
    have := Int.mul_nonneg (Int.natCast_nonneg i) pos
    omega
  · have neg : 0 ≤ -d := by omega
    have s := Int.mul_le_mul_of_nonneg_right le neg
    have t := Int.mul_nonneg (Int.natCast_nonneg i) neg
    simp only [Int.mul_neg] at s t
    omega

#print axioms spread
#print axioms progression
#print axioms between
end Series
