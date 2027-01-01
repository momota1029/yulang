import Std

/-! Recover an integer sequence from a recurrence of its second difference.
    The coefficients are in ascending order. All identities hold independently
    for every coordinate. The identities for a and b express exact division. -/
namespace Trend

abbrev Seq := Nat → Int
abbrev Poly := List Int

def eval (x : Seq) (k : Nat) : Poly → Int
  | [] => 0
  | c :: p => c * x k + eval x (k+1) p

/-- Apply E^n - p(E), where E is the forward shift. -/
def residual (x : Seq) (n : Nat) (p : Poly) : Seq :=
  fun k => x (k+n) - eval x k p

def delta (x : Seq) : Seq := fun k => x (k+1) - x k
def mass (p : Poly) := eval (fun _ => 1) 0 p
def moment (p : Poly) := eval (fun k => k) 0 p

variable (x : Seq) (n m : Nat) (p c : Poly)

private theorem evalShift (k l : Nat) :
    eval (fun i => x (i+l)) k p = eval x (k+l) p := by
  induction p generalizing k with
  | nil => rfl
  | cons a p ih => rw [eval, eval, ih, Nat.succ_add]

private theorem evalSub (y : Seq) (k : Nat) :
    eval (fun i => x i - y i) k p = eval x k p - eval y k p := by
  induction p generalizing k with
  | nil => simp [eval]
  | cons a p ih => rw [eval, ih, eval, eval, Int.mul_sub]; omega

private theorem evalAddMul (y : Seq) (a : Int) (k : Nat) :
    eval (fun i => a*x i + y i) k p = a * eval x k p + eval y k p := by
  induction p generalizing k with
  | nil => simp [eval]
  | cons b p ih =>
    rw [eval, ih, eval, eval, Int.mul_add, Int.mul_add a, ← Int.mul_assoc b a,
        Int.mul_comm b a, Int.mul_assoc]
    omega

private theorem evalCommute (k : Nat) :
    eval (fun i => eval x i c) k p = eval (fun i => eval x i p) k c := by
  induction c generalizing k with
  | nil =>
    simp only [eval]
    induction p generalizing k <;> simp_all [eval]
  | cons a c ih =>
    simp only [eval]
    rw [evalAddMul, evalShift (fun i => eval x i c), ih]

/-- Q(E) applied to the extrapolation error equals (E^n-p(E)) applied to Q(E)x. -/
theorem commute :
    residual (residual x n p) m c = residual (residual x m c) n p := by
  funext k
  unfold residual
  simp only [evalSub, evalShift]
  rw [evalCommute x c p, Nat.add_right_comm k m n]
  omega

theorem deltaResidual : delta (residual x n p) = residual (delta x) n p := by
  funext k
  unfold delta residual
  simp only [evalSub, evalShift]
  rw [Nat.succ_add, Nat.succ_eq_add_one]
  omega

variable {x n m p c}

/-- A representative for E^n on the second differences leaves a linear trend. -/
theorem trend (h : ∀ k, delta (delta x) (k+n) = eval (delta (delta x)) k p) :
    ∀ k, residual x n p k = residual x n p 0 + k * delta (residual x n p) 0 := by
  have zero (k : Nat) : delta (delta (residual x n p)) k = 0 := by
    rw [deltaResidual, deltaResidual, residual, h k, Int.sub_self]
  have fixed (k : Nat) : delta (residual x n p) k = delta (residual x n p) 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have eq := zero k
      unfold delta at *
      omega
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have eq := fixed k
    simp only [Int.natCast_succ, Int.add_mul, Int.one_mul]
    unfold delta at *
    omega

private theorem evalAffine {u : Seq} {A B : Int}
    (h : ∀ k, u k = A + k*B) (p : Poly) (k : Nat) :
    eval u k p = eval (fun _ => 1) k p * A + eval (fun i => i) k p * B := by
  induction p generalizing k with
  | nil => simp [eval]
  | cons c p ih =>
    rw [eval, ih, eval, eval, h k, Int.mul_add, Int.add_mul, Int.add_mul, Int.mul_one,
        Int.mul_assoc c]
    omega

private theorem residualAffine {u : Seq} (h : ∀ k, u k = u 0 + k*delta u 0)
    (m : Nat) (c : Poly) :
    residual u m c 0 = (1 - mass c)*u 0 + (m - moment c)*delta u 0 ∧
    delta (residual u m c) 0 = (1 - mass c)*delta u 0 := by
  constructor
  · rw [residual, Nat.zero_add, evalAffine h, h m, mass, moment]
    rw [Int.sub_mul, Int.sub_mul, Int.one_mul]
    omega
  · have fixed (k : Nat) : delta u k = delta u 0 + k * 0 := by
      change u (k+1) - u k = _
      rw [h (k+1), h k, Int.natCast_succ, Int.add_mul]
      rw [Int.one_mul, Int.mul_zero]
      omega
    rw [deltaResidual, residual, Nat.zero_add, evalAffine fixed, fixed m, mass]
    simp only [Int.sub_mul, Int.one_mul, Int.mul_zero]
    omega

/-- Annihilator Q = X^m - c and error polynomial R = X^n - p on Δ²x.
    Here q = Q(1), q' = Q'(1), A = R(1)/q, B = (R'(1)-A*q')/q. -/
theorem correct
    (hr : ∀ k, delta (delta x) (k+n) = eval (delta (delta x)) k p)
    (hc : ∀ k, delta (delta x) (k+m) = eval (delta (delta x)) k c)
    {a b : Int} (nonzero : 1 - mass c ≠ 0)
    (value : (1-mass c)*a = 1-mass p)
    (slope : (1-mass c)*b = (n-moment p) - a*(m-moment c)) :
    x n = eval x 0 p + a * residual x m c 0 + b * delta (residual x m c) 0 := by
  obtain ⟨z, dz⟩ := residualAffine (trend hr) m c
  obtain ⟨v, dv⟩ := residualAffine (trend hc) n p
  rw [commute] at z dz
  have ds : delta (residual x n p) 0 = a * delta (residual x m c) 0 := by
    apply Int.eq_of_mul_eq_mul_left nonzero
    rw [← Int.mul_assoc, value, ← dz, dv]
  rw [ds, v, ← value] at z
  have ans : residual x n p 0 =
      a * residual x m c 0 + b * delta (residual x m c) 0 := by
    apply Int.eq_of_mul_eq_mul_left nonzero
    rw [Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc _ b, slope,
        Int.sub_mul (n - moment p), Int.mul_comm a (m - moment c), Int.mul_assoc (m - moment c) a]
    omega
  rw [residual, Nat.zero_add] at ans
  omega

#print axioms commute
#print axioms deltaResidual
#print axioms trend
#print axioms correct

end Trend
