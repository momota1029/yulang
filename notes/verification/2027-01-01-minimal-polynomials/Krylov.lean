import Std

/-! Exact integer arithmetic on one orbit. The relation is required on every
    coordinate at once. Neither finding the relation, proving minimality, nor
    the machine limits on intermediate values are part of this model. -/
namespace Krylov

abbrev Vec (I : Type) := I → Int
abbrev Poly := List Int
variable {I : Type}

def orbit (A : Vec I → Vec I) (v : Vec I) : Nat → Vec I
  | 0 => v
  | k+1 => A (orbit A v k)

/-- Coefficients are stored in ascending order of degree. -/
def eval (x : Nat → Vec I) (s : Nat) : Poly → Vec I
  | [] => fun _ => 0
  | a :: p => fun i => a * x s i + eval x (s+1) p i

def Represents (x : Nat → Vec I) (p : Poly) (n : Nat) : Prop :=
  ∀ s, eval x s p = x (s+n)

structure Linear (A : Vec I → Vec I) : Prop where
  zero : A (fun _ => 0) = fun _ => 0
  addMul : ∀ (a : Int) (u v : Vec I),
    A (fun i => a * u i + v i) = fun i => a * A u i + A v i

variable {A : Vec I → Vec I} {v : Vec I} {c : Poly}

private theorem evalNext (lin : Linear A) (s : Nat) (p : Poly) :
    eval (orbit A v) (s+1) p = A (eval (orbit A v) s p) := by
  induction p generalizing s with
  | nil => exact lin.zero.symm
  | cons a p ih =>
    rw [eval, eval, lin.addMul, ih]
    rfl

/-- The one vector equality checked at the initial state holds after any shift. -/
theorem recurrence (lin : Linear A)
    (cert : eval (orbit A v) 0 c = orbit A v c.length) :
    Represents (orbit A v) c c.length := by
  intro s
  induction s with
  | zero => simpa using cert
  | succ s ih => rw [evalNext lin, ih, Nat.succ_add, orbit]

def axpy (a : Int) : Poly → Poly → Poly
  | [], q => q
  | b :: p, q => (a * b + q.headD 0) :: axpy a p q.tail

def mul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => axpy a q (0 :: mul p q)

variable {x : Nat → Vec I} {p q : Poly} {n : Nat}

private theorem evalAxpy (s : Nat) (a : Int) (l r : Poly) (i : I) :
    eval x s (axpy a l r) i = a * eval x s l i + eval x s r i := by
  induction l generalizing s r with
  | nil => simp [eval, axpy]
  | cons b l ih =>
    cases r <;> simp only [axpy, eval, List.headD, List.tail, ih, Int.mul_add,
                            Int.add_mul, Int.mul_assoc] <;> omega

/-- Convolution with a representative of X^n shifts every term by n. -/
theorem product (hq : Represents x q n) (p : Poly) (s : Nat) :
    eval x s (mul p q) = eval x (s+n) p := by
  induction p generalizing s with
  | nil => rfl
  | cons a p ih =>
    funext i
    rw [mul, evalAxpy, hq s, eval, ih, Nat.succ_add, eval]
    simp

private theorem evalSplit (s d : Nat) (p : Poly) (i : I) :
    eval x s p i = eval x s (p.take d) i + eval x (s+d) (p.drop d) i := by
  induction d generalizing s p with
  | zero => simp [eval]
  | succ d ih =>
    cases p with
    | nil => simp [eval]
    | cons a p =>
      simp only [List.take_succ_cons, List.drop_succ_cons, eval]
      rw [ih (s+1) p, show s+1+d = s+(d+1) by omega]
      omega

/-- Replace the entire high part X^d h by h c in one pass. -/
def pass (c p : Poly) : Poly :=
  axpy 1 (p.take c.length) (mul (p.drop c.length) c)

theorem reduceHigh (hc : Represents x c c.length) (s : Nat) (p : Poly) :
    eval x s (pass c p) = eval x s p := by
  funext i
  rw [pass, evalAxpy, product hc, Int.one_mul]
  exact (evalSplit s c.length p i).symm

def passes (c : Poly) : Nat → Poly → Poly
  | 0, p => p
  | k+1, p => passes c k (pass c p)

def reduce (c p : Poly) := passes c (p.length - c.length) p

private theorem evalReduce (hc : Represents x c c.length) (s : Nat) (p : Poly) :
    eval x s (reduce c p) = eval x s p := by
  suffices ∀ k p, eval x s (passes c k p) = eval x s p from this _ _
  intro k
  induction k with
  | zero => intro p; rfl
  | succ k ih => intro p; rw [passes, ih, reduceHigh hc]

private theorem lengthAxpy (a : Int) (l r : Poly) :
    (axpy a l r).length ≤ max l.length r.length := by
  induction l generalizing r with
  | nil => simp [axpy]
  | cons b l ih =>
    have h := ih r.tail
    simp only [axpy, List.length_cons, List.length_tail] at *
    omega

private theorem lengthMul (pos : q.length > 0) (p : Poly) :
    (mul p q).length + 1 ≤ p.length + q.length := by
  induction p with
  | nil => simp [mul]; omega
  | cons a p ih =>
    have h := lengthAxpy a q (0 :: mul p q)
    simp only [mul, List.length_cons] at *
    omega

private theorem lengthPass (pos : c.length > 0) (p : Poly) :
    (pass c p).length ≤ max c.length (p.length - 1) := by
  have h := lengthAxpy 1 (p.take c.length) (mul (p.drop c.length) c)
  have m := lengthMul pos (p.drop c.length)
  simp only [List.length_take, List.length_drop] at *
  unfold pass
  omega

theorem short (pos : c.length > 0) (p : Poly) : (reduce c p).length ≤ c.length := by
  suffices ∀ (k : Nat) (p : Poly), p.length ≤ c.length + k →
      (passes c k p).length ≤ c.length from this _ p (by omega)
  intro k
  induction k with
  | zero => intro p h; simpa [passes] using h
  | succ k ih =>
    intro p h
    rw [passes]
    apply ih
    have step := lengthPass pos p
    omega

/-- Square the reduced high bits and consume the next bit. -/
def power (c : Poly) (n : Nat) : Poly :=
  if n = 0 then [1] else
    let h := power c (n/2)
    let square := mul h h
    reduce c (if n % 2 = 0 then square else 0 :: square)
termination_by n
decreasing_by omega

theorem binary (hc : Represents x c c.length) (n : Nat) :
    Represents x (power c n) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s
    rw [power]
    split
    · subst n; funext i; simp [eval]
    · have half := ih (n/2) (by omega)
      rw [evalReduce hc]
      split
      · rw [product half, half, show s+n/2+n/2 = s+n by omega]
      · funext i
        rw [eval, product half, half, show s+1+n/2+n/2 = s+n by omega]
        simp

theorem reconstruct (lin : Linear A) (pos : c.length > 0)
    (cert : eval (orbit A v) 0 c = orbit A v c.length) (n : Nat) :
    (power c n).length ≤ c.length ∧ eval (orbit A v) 0 (power c n) = orbit A v n := by
  constructor
  · rw [power]
    split
    · simp; omega
    · exact short pos _
  · simpa using binary (recurrence lin cert) n 0

#print axioms recurrence
#print axioms product
#print axioms reduceHigh
#print axioms short
#print axioms binary
#print axioms reconstruct
end Krylov
