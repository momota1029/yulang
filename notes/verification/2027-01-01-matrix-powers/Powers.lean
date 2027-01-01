import Std

/-! A counted edge has already been checked to perform the same affine
    update on every traversal. This model concerns exact integer arithmetic.
    Decoding the edge, storage limits and continuation accounting are external. -/
namespace Powers

variable {I : Type}
abbrev Vec (I : Type) := I → Int

structure Affine (I : Type) where
  row : I → Vec I
  bias : Vec I

def dot : List I → Vec I → Vec I → Int
  | [], _, _ => 0
  | i :: rest, a, x => a i * x i + dot rest a x

variable (indices : List I)

def linear (A : Affine I) (x : Vec I) : Vec I := fun i => dot indices (A.row i) x

def step (A : Affine I) (x : Vec I) : Vec I := fun i => linear indices A x i + A.bias i

/-- A after B has coefficients A B and offset A b + a. -/
def compose (A B : Affine I) : Affine I where
  row i j := dot indices (A.row i) (fun k => B.row k j)
  bias := step indices A B.bias

/-- Consume the low bit before squaring the current affine update. -/
def power (A : Affine I) (n : Nat) (x : Vec I) : Vec I :=
  if n = 0 then x else
    power (compose indices A A) (n / 2) (if n % 2 = 0 then x else step indices A x)
termination_by n
decreasing_by omega

def iterate {S : Type} (f : S → S) : Nat → S → S
  | 0, x => x
  | n+1, x => iterate f n (f x)

private theorem dotRow (a b x : Vec I) (c : Int) :
    dot indices (fun j => c * a j + b j) x =
      c * dot indices a x + dot indices b x := by
  induction indices with
  | nil => simp [dot]
  | cons j js ih =>
    simp only [dot, ih, Int.mul_add, Int.add_mul, Int.mul_assoc]
    omega

private theorem dotProduct (rows : List I) (a : Vec I) (B : Affine I) (x : Vec I) :
    dot indices (fun j => dot rows a (fun k => B.row k j)) x =
      dot rows a (linear indices B x) := by
  induction rows with
  | nil =>
    simp only [dot]
    induction indices <;> simp_all [dot]
  | cons k ks ih =>
    simp only [dot]
    rw [dotRow, ih]
    rfl

private theorem dotAdd (a x y : Vec I) :
    dot indices a (fun j => x j + y j) = dot indices a x + dot indices a y := by
  induction indices with
  | nil => simp [dot]
  | cons j js ih =>
    simp only [dot, ih, Int.mul_add]
    omega

theorem composeStep (A B : Affine I) (x : Vec I) :
    step indices (compose indices A B) x = step indices A (step indices B x) := by
  funext i
  change dot indices (fun j => dot indices (A.row i) (fun k => B.row k j)) x +
      (dot indices (A.row i) B.bias + A.bias i) =
    dot indices (A.row i) (fun j => linear indices B x j + B.bias j) + A.bias i
  rw [dotProduct, dotAdd, Int.add_assoc]

private theorem twice {S : Type} (f : S → S) (n : Nat) (x : S) :
    iterate (fun y => f (f y)) n x = iterate f (2*n) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n+1) = 2*n+1+1 by omega, iterate, ih]
    rfl

theorem powerStep (A : Affine I) (n : Nat) (x : Vec I) :
    power indices A n x = iterate (step indices A) n x := by
  induction n using Nat.strongRecOn generalizing A x with
  | ind n ih =>
    rw [power]
    split
    · subst n; rfl
    · rw [ih (n/2) (by omega),
          show step indices (compose indices A A) =
            fun y => step indices A (step indices A y) from funext (composeStep indices A A),
          twice]
      split
      · rw [show 2 * (n/2) = n by omega]
      · exact (congrArg (fun m => iterate (step indices A) m x)
                   (show 2 * (n/2) + 1 = n by omega))

def diff (x y : Vec I) : Vec I := fun i => x i - y i

theorem stepDiff (A : Affine I) (x y : Vec I) :
    diff (step indices A x) (step indices A y) = linear indices A (diff x y) := by
  funext i
  simp only [diff, step, linear, Int.add_sub_add_right]
  induction indices with
  | nil => simp [dot]
  | cons j js ih =>
    simp only [dot, diff, Int.mul_sub]
    omega

/-- With the same trip count, adjacent inputs a fixed distance apart
    produce outputs a fixed distance apart, including nonzero offsets. -/
theorem fixedCount (A : Affine I) (n : Nat) (x y : Vec I) :
    diff (power indices A n x) (power indices A n y) =
      iterate (linear indices A) n (diff x y) := by
  rw [powerStep, powerStep]
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => rw [iterate, iterate, ih, stepDiff, iterate]

#print axioms composeStep
#print axioms powerStep
#print axioms stepDiff
#print axioms fixedCount
end Powers
