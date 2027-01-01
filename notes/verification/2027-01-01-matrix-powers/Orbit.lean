import Std

/-! Exact integer orbits. The difference law for the update is the conclusion
    of Powers.stepDiff. For each intermediate value, including dead operations,
    the same law must hold for its expression as a function of the entry state. -/
namespace Orbit

variable {I : Type}
abbrev Vec (I : Type) := I → Int

def diff (x y : Vec I) : Vec I := fun i => x i - y i
def shift (x h : Vec I) (q : Nat) : Vec I := fun i => x i + q * h i

private theorem shiftZero (x h : Vec I) : shift x h 0 = x := by
  funext i
  simp [shift]

variable (f L : Vec I → Vec I)

def iterate : Nat → Vec I → Vec I
  | 0, x => x
  | n+1, x => iterate n (f x)

private theorem add (m n : Nat) (x : Vec I) :
    iterate f (m + n) x = iterate f n (iterate f m x) := by
  rw [Nat.add_comm]
  induction m generalizing x with
  | zero => rfl
  | succ m ih => exact ih (f x)

/-- Every scalar affine expression has constant slope on a translated orbit. -/
theorem along (v a : Vec I → Int) (law : ∀ x y, v x - v y = a (diff x y))
    (x h : Vec I) (q : Nat) : v (shift x h q) = v x + q * a h := by
  induction q with
  | zero => simp [shiftZero]
  | succ q ih =>
    have delta : diff (shift x h (q+1)) (shift x h q) = h := by
      funext i
      simp only [diff, shift, Int.natCast_succ, Int.add_mul, Int.one_mul]
      omega
    have step := law (shift x h (q+1)) (shift x h q)
    rw [delta, ih] at step
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

variable (affine : ∀ x y, diff (f x) (f y) = L (diff x y))
include affine

theorem fixed (x y : Vec I) (same : diff (f y) y = diff (f x) x) :
    L (diff y x) = diff y x := by
  rw [← affine]
  funext i
  have eq := congrFun same i
  simp only [diff] at eq ⊢
  omega

theorem translate (h : Vec I) (fixes : L h = h) (x : Vec I) (q r : Nat) :
    iterate f r (shift x h q) = shift (iterate f r x) h q := by
  have move (y : Vec I) : f (shift y h q) = shift (f y) h q := by
    funext i
    have eq := along (fun z => f z i) (fun z => L z i)
      (fun u v => congrFun (affine u v) i) y h q
    rw [fixes] at eq
    exact eq
  induction r generalizing x with
  | zero => rfl
  | succ r ih => rw [iterate, move, ih, iterate]

variable (x : Vec I) (p : Nat)
    (same : diff (f (iterate f p x)) (iterate f p x) = diff (f x) x)
include same

/-- A matching increment after p steps repeats the whole block up to translation. -/
theorem jump (q r : Nat) :
    iterate f (q*p+r) x = shift (iterate f r x) (diff (iterate f p x) x) q := by
  have move := translate f L affine _ (fixed f L affine _ _ same)
  have blocks : iterate f (q*p) x = shift x (diff (iterate f p x) x) q := by
    induction q with
    | zero => simp [iterate, shiftZero]
    | succ q ih =>
      rw [Nat.succ_mul, add, ih, move]
      funext i
      simp only [shift, diff, Int.natCast_succ, Int.add_mul, Int.one_mul]
      omega
  rw [add, blocks, move]

/-- At each fixed position r, checking both endpoint values suffices even
    when the slope is negative. The last block may be partial. -/
theorem endpoints (v a : Vec I → Int) (law : ∀ u w, v u - v w = a (diff u w))
    (r N q : Nat) (le : q ≤ N) (lo hi : Int)
    (first : lo ≤ v (iterate f r x) ∧ v (iterate f r x) ≤ hi)
    (last : lo ≤ v (iterate f (N*p+r) x) ∧ v (iterate f (N*p+r) x) ≤ hi) :
    lo ≤ v (iterate f (q*p+r) x) ∧ v (iterate f (q*p+r) x) ≤ hi := by
  simp only [jump f L affine x p same, along v a law] at last ⊢
  rcases Int.le_total 0 (a (diff (iterate f p x) x)) with up | down
  · have bound := Int.mul_le_mul_of_nonneg_right (show (q : Int) ≤ N by omega) up
    have sign := Int.mul_nonneg (show (0 : Int) ≤ q by omega) up
    constructor <;> omega
  · have bound := Int.mul_le_mul_of_nonpos_right (show (q : Int) ≤ N by omega) down
    have sign := Int.mul_nonpos_of_nonneg_of_nonpos (show (0 : Int) ≤ q by omega) down
    constructor <;> omega

#print axioms along
#print axioms fixed
#print axioms translate
#print axioms jump
#print axioms endpoints
end Orbit
