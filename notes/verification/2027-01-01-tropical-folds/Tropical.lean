import Std

/-! Sparse integer min-plus and max-plus transitions. A missing weight
    represents +∞ for min and −∞ for max. All finite weights are exact. -/
namespace Tropical

abbrev Weight := Option Int

def plus (maximize : Bool) : Weight → Weight → Weight
  | none, b => b
  | a, none => a
  | some a, some b => some (if maximize then max a b else min a b)

def times : Weight → Weight → Weight
  | some a, some b => some (a + b)
  | _, _ => none

variable (m : Bool)

theorem plus_zero (a : Weight) : plus m a none = a := by
  cases a <;> rfl

theorem plus_assoc (a b c : Weight) :
    plus m (plus m a b) c = plus m a (plus m b c) := by
  cases a <;> cases b <;> cases c <;> cases m <;> simp [plus] <;> omega

theorem plus_comm (a b : Weight) : plus m a b = plus m b a := by
  cases a <;> cases b <;> cases m <;> simp [plus] <;> omega

theorem plus_idem (a : Weight) : plus m a a = a := by
  cases a <;> cases m <;> simp [plus]

theorem times_assoc (a b c : Weight) :
    times (times a b) c = times a (times b c) := by
  cases a <;> cases b <;> cases c <;> simp [times, Int.add_assoc]

theorem times_comm (a b : Weight) : times a b = times b a := by
  cases a <;> cases b <;> simp [times, Int.add_comm]

theorem times_zero (a : Weight) : times a none = none := by
  cases a <;> rfl

theorem times_one (a : Weight) : times a (some 0) = a := by
  cases a <;> simp [times]

theorem times_plus (a b c : Weight) :
    times a (plus m b c) = plus m (times a b) (times a c) := by
  cases a <;> cases b <;> cases c <;> cases m <;> simp [times, plus] <;> omega

variable {I : Type}

abbrev Vec (I : Type) := I → Weight
abbrev Matrix (I : Type) := I → I → Weight

def total (xs : List I) (f : Vec I) : Weight :=
  xs.foldr (fun i a => plus m (f i) a) none

theorem times_total (xs : List I) (f : Vec I) (a : Weight) :
    times a (total m xs f) = total m xs (fun i => times a (f i)) := by
  induction xs with
  | nil => cases a <;> rfl
  | cons i xs ih =>
    change times a (plus m (f i) (total m xs f)) = plus m _ (total m xs _)
    rw [times_plus, ih]

theorem total_times (xs : List I) (f : Vec I) (a : Weight) :
    times (total m xs f) a = total m xs (fun i => times (f i) a) := by
  rw [times_comm, times_total]
  exact congrArg (total m xs) (funext fun i => times_comm a (f i))

theorem plus_total (xs : List I) (f g : Vec I) :
    plus m (total m xs f) (total m xs g) = total m xs (fun i => plus m (f i) (g i)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change plus m (plus m (f i) (total m xs f)) (plus m (g i) (total m xs g)) =
      plus m (plus m (f i) (g i)) (total m xs _)
    rw [← ih, plus_assoc, ← plus_assoc m _ (g i), plus_comm m _ (g i), plus_assoc, plus_assoc]

theorem exchange (xs ys : List I) (f : Matrix I) :
    total m xs (fun i => total m ys (f i)) =
      total m ys (fun j => total m xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    change none = total m ys (fun _ => none)
    induction ys with
    | nil => rfl
    | cons j ys ih => exact ih
  | cons i xs ih =>
    change plus m (total m ys (f i)) (total m xs _) = _
    rw [ih, plus_total]
    rfl

def act (xs : List I) (a : Matrix I) (x : Vec I) : Vec I :=
  fun i => total m xs (fun j => times (a i j) (x j))

def mul (xs : List I) (a b : Matrix I) : Matrix I :=
  fun i k => total m xs (fun j => times (a i j) (b j k))

/-- The right matrix acts first. The list enumerates the coordinates.
    The identity does not require a particular ordering or dimension. -/
theorem compose (xs : List I) (a b : Matrix I) (x : Vec I) :
    act m xs (mul m xs a b) x = act m xs a (act m xs b x) := by
  funext i
  simp only [act, mul, total_times, times_total, times_assoc]
  exact exchange m xs xs (fun k j => times (a i j) (times (b j k) (x k)))

def run (xs : List I) (a : Matrix I) (x : Vec I) : Nat → Vec I
  | 0 => x
  | n+1 => run xs a (act m xs a x) n

theorem double (xs : List I) (a : Matrix I) (x : Vec I) (n : Nat) :
    run m xs (mul m xs a a) x n = run m xs a x (2*n) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [run, compose, ih, Nat.mul_succ]
    rfl

/-- Read the low bit, apply the current power on a set bit, and square
    the matrix before the next bit. No matrix identity is needed. -/
def binary (xs : List I) (a : Matrix I) (x : Vec I) (n : Nat) : Vec I :=
  if n = 0 then x
  else
    let y := if n % 2 = 1 then act m xs a x else x
    binary xs (mul m xs a a) y (n / 2)
termination_by n
decreasing_by omega

theorem fold (xs : List I) (a : Matrix I) (x : Vec I) (n : Nat) :
    binary m xs a x n = run m xs a x n := by
  induction n using Nat.strongRecOn generalizing a x with
  | ind n ih =>
    rw [binary]
    split
    · subst n
      rfl
    · simp only [ih (n/2) (by omega), double]
      split
      · rw [← run, show (2*(n/2)).succ = n by omega]
      · rw [show 2*(n/2) = n by omega]

#print axioms plus_zero
#print axioms plus_assoc
#print axioms plus_comm
#print axioms plus_idem
#print axioms times_assoc
#print axioms times_comm
#print axioms times_zero
#print axioms times_one
#print axioms times_plus
#print axioms times_total
#print axioms total_times
#print axioms plus_total
#print axioms exchange
#print axioms compose
#print axioms double
#print axioms fold

end Tropical
