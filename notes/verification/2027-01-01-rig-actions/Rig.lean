import Std

/-! A common doubling argument for simultaneous updates. The coordinates
    below are mathematical values. Packing, bounds checks and recognition
    of the original callback are outside the statement. -/
namespace Repeated

variable {Op X : Type} (act : Op → X → X) (square : Op → Op)

def run (a : Op) (x : X) : Nat → X
  | 0 => x
  | n+1 => run a (act a x) n

def binary (a : Op) (x : X) (n : Nat) : X :=
  if n = 0 then x
  else
    let y := if n % 2 = 1 then act a x else x
    binary (square a) y (n / 2)
termination_by n
decreasing_by omega

variable (twice : ∀ a x, act (square a) x = act a (act a x))
include twice

theorem double (a : Op) (x : X) (n : Nat) :
    run act (square a) x n = run act a x (2*n) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [run, twice, ih, Nat.mul_succ]
    rfl

/-- Only the action of a square is needed. -/
theorem fold (a : Op) (x : X) (n : Nat) :
    binary act square a x n = run act a x n := by
  induction n using Nat.strongRecOn generalizing a x with
  | ind n ih =>
    rw [binary]
    split
    · subst n
      rfl
    · simp only [ih (n/2) (by omega), double act square twice]
      split
      · rw [← run, show (2*(n/2)).succ = n by omega]
      · rw [show 2*(n/2) = n by omega]

end Repeated

namespace Matrix

/-- Multiplication can be noncommutative and need not have a unit. -/
structure Laws (V : Type) where
  zero : V
  plus : V → V → V
  times : V → V → V
  plus_zero : ∀ a, plus a zero = a
  plus_comm : ∀ a b, plus a b = plus b a
  plus_assoc : ∀ a b c, plus (plus a b) c = plus a (plus b c)
  times_assoc : ∀ a b c, times (times a b) c = times a (times b c)
  zero_times : ∀ a, times zero a = zero
  times_zero : ∀ a, times a zero = zero
  plus_times : ∀ a b c, times (plus a b) c = plus (times a c) (times b c)
  times_plus : ∀ a b c, times a (plus b c) = plus (times a b) (times a c)

variable {I V : Type} (r : Laws V)

abbrev Mat (I V : Type) := I → I → V

def dot (xs : List I) (a x : I → V) : V :=
  xs.foldr (fun j z => r.plus (r.times (a j) (x j)) z) r.zero

def act (xs : List I) (a : Mat I V) (x : I → V) : I → V :=
  fun i => dot r xs (a i) x

def mul (xs : List I) (a b : Mat I V) : Mat I V :=
  fun i k => dot r xs (a i) (fun j => b j k)

theorem zero_dot (xs : List I) (x : I → V) :
    dot r xs (fun _ => r.zero) x = r.zero := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change r.plus (r.times r.zero (x i)) (dot r xs _ x) = _
    rw [r.zero_times, ih, r.plus_zero]

/-- A left linear combination of rows acts on the same input vector. -/
theorem linear (xs : List I) (a : V) (b c x : I → V) :
    dot r xs (fun k => r.plus (r.times a (b k)) (c k)) x =
      r.plus (r.times a (dot r xs b x)) (dot r xs c x) := by
  induction xs with
  | nil => simp only [dot, List.foldr_nil, r.times_zero, r.plus_zero]
  | cons i xs ih =>
    change r.plus (r.times (r.plus (r.times a (b i)) (c i)) (x i)) (dot r xs _ x) =
      r.plus (r.times a (r.plus (r.times (b i) (x i)) (dot r xs b x)))
        (r.plus (r.times (c i) (x i)) (dot r xs c x))
    rw [r.plus_times, r.times_assoc, ih, r.times_plus, r.plus_assoc,
        ← r.plus_assoc _ (r.times a (dot r xs b x)), r.plus_comm _ (r.times a (dot r xs b x)),
        r.plus_assoc, r.plus_assoc]

/-- The right factor acts first. No ordering or uniqueness condition
    on the list of coordinates is required. -/
theorem compose (xs : List I) (a b : Mat I V) (x : I → V) :
    act r xs (mul r xs a b) x = act r xs a (act r xs b x) := by
  suffices h : ∀ ys, act r xs (mul r ys a b) x = act r ys a (act r xs b x) from h xs
  intro ys
  funext i
  induction ys with
  | nil => exact zero_dot r xs x
  | cons j ys ih =>
    change dot r xs (fun k => r.plus (r.times (a i j) (b j k)) (mul r ys a b i k)) x =
      r.plus (r.times (a i j) (act r xs b x j)) (act r ys a (act r xs b x) i)
    rw [linear, ← ih]
    rfl

theorem fold (xs : List I) (a : Mat I V) (x : I → V) (n : Nat) :
    Repeated.binary (act r xs) (fun b => mul r xs b b) a x n =
      Repeated.run (act r xs) a x n :=
  Repeated.fold _ _ (fun b y => compose r xs b b y) a x n

def boolean : Laws Bool where
  zero := false
  plus := (· || ·)
  times := (· && ·)
  plus_zero := by decide
  plus_comm := by decide
  plus_assoc := by decide
  times_assoc := by decide
  zero_times := by decide
  times_zero := by decide
  plus_times := by decide
  times_plus := by decide

def integer : Laws Int where
  zero := 0
  plus := (· + ·)
  times := (· * ·)
  plus_zero := Int.add_zero
  plus_comm := Int.add_comm
  plus_assoc := Int.add_assoc
  times_assoc := Int.mul_assoc
  zero_times := Int.zero_mul
  times_zero := Int.mul_zero
  plus_times := Int.add_mul
  times_plus := Int.mul_add

theorem boolean_fold (xs : List I) (a : Mat I Bool) (x : I → Bool) (n : Nat) :
    Repeated.binary (act boolean xs) (fun b => mul boolean xs b b) a x n =
      Repeated.run (act boolean xs) a x n := fold boolean xs a x n

theorem integer_fold (xs : List I) (a : Mat I Int) (x : I → Int) (n : Nat) :
    Repeated.binary (act integer xs) (fun b => mul integer xs b b) a x n =
      Repeated.run (act integer xs) a x n := fold integer xs a x n

#print axioms Repeated.double
#print axioms Repeated.fold
#print axioms zero_dot
#print axioms linear
#print axioms compose
#print axioms fold
#print axioms boolean
#print axioms integer
#print axioms boolean_fold
#print axioms integer_fold

end Matrix
