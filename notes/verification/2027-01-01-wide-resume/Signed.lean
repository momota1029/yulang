import Std

/-! Signed binary powering for X² = t X + s with s² = 1.
    A pair (u,v) represents u X + v. The stored norm is the third field.
    The proof uses unbounded integers. It makes no claim about costs. -/
namespace SignedShift

structure Pair where
  u : Int
  v : Int
  d : Int

variable (t s : Int)

def norm (a b : Int) := b*b + t*a*b - s*a*a

def next (p : Pair) : Pair := ⟨t*p.u + p.v, s*p.u, -s*p.d⟩
def back (p : Pair) : Pair := ⟨s*p.v, p.u - s*t*p.v, -s*p.d⟩

theorem inverse (unit : s*s = 1) (p : Pair) :
    next t s (back t s p) = p ∧ back t s (next t s p) = p := by
  cases p
  simp only [next, back, Pair.mk.injEq]
  grind

theorem normNext (a b : Int) :
    norm t s (t*a+b) (s*a) = -s * norm t s a b := by
  unfold norm
  grind

theorem normBack (unit : s*s = 1) (a b : Int) :
    norm t s (s*b) (a-s*t*b) = -s * norm t s a b := by
  unfold norm
  grind

/-- Two squares suffice because the norm determines the cross product. -/
def square (p : Pair) : Pair :=
  let a := p.u * p.u
  let b := p.v * p.v
  ⟨t*a + 2*((p.d - b + s*a).tdiv t), b + s*a, 1⟩

def parent (n : Nat) := if n % 8 = 7 then (n+1)/2 else n/2

theorem retreat (n : Nat) (h : n % 8 = 7) :
    2*((n+1)/2) - 1 = n ∧ (n+1)/2 < n := by omega

theorem smaller (n : Nat) (h : 0 < n) : parent n < n := by
  unfold parent
  split <;> omega

def power (n : Nat) : Pair :=
  if n = 0 then ⟨0, 1, 1⟩
  else if n = 1 then ⟨1, 0, -s⟩
  else
    let p := square t s (power (parent n))
    if n % 8 = 7 then back t s p else if n % 2 = 1 then next t s p else p
termination_by n
decreasing_by exact smaller n (by omega)

variable (f : Nat → Int)

structure Valid (n : Nat) (p : Pair) : Prop where
  value : ∀ i, f (i+n) = p.u * f (i+1) + p.v * f i
  known : norm t s p.u p.v = p.d
  unit : p.d * p.d = 1

variable (recurrence : ∀ i, f (i+2) = t*f (i+1) + s*f i)
include recurrence

theorem twice (nz : t ≠ 0) (n : Nat) (p : Pair) (h : Valid t s f n p) :
    Valid t s f (2*n) (square t s p) := by
  have cross : p.d - p.v*p.v + s*(p.u*p.u) = (p.u*p.v)*t := by
    rw [← h.known]
    unfold norm
    grind
  unfold square
  dsimp only
  rw [cross, Int.mul_tdiv_cancel _ nz]
  constructor
  · intro i
    rw [show i+2*n = i+n+n by omega, h.value (i+n),
        show i+n+1 = i+1+n by omega, h.value (i+1), h.value i, recurrence i]
    dsimp
    grind
  · have d := h.unit
    rw [← h.known] at d
    unfold norm at d ⊢
    dsimp
    grind
  · rfl

theorem advance (unit : s*s = 1) (n : Nat) (p : Pair) (h : Valid t s f n p) :
    Valid t s f (n+1) (next t s p) := by
  constructor
  · intro i
    rw [show i+(n+1) = i+1+n by omega, h.value (i+1), recurrence i]
    simp only [next]
    grind
  · simp only [next, normNext, h.known]
  · have d := h.unit
    simp only [next]
    grind

theorem previous (unit : s*s = 1) (n : Nat) (p : Pair) (h : Valid t s f (n+1) p) :
    Valid t s f n (back t s p) := by
  constructor
  · intro i
    have step := recurrence (i+n)
    rw [show i+n+2 = i+1+(n+1) by omega, h.value (i+1), recurrence i,
        show i+n+1 = i+(n+1) by omega, h.value i] at step
    simp only [back]
    grind
  · simp only [back, normBack t s unit, h.known]
  · have d := h.unit
    simp only [back]
    grind

/-- For a run of at least three trailing ones, double the rounded-up
    half and take one step back. All other odd indices step forward. -/
theorem correct (unit : s*s = 1) (nz : t ≠ 0) (n : Nat) :
    Valid t s f n (power t s n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [power]
    split
    · subst n
      exact ⟨by simp, by simp [norm], rfl⟩
    · split
      · subst n
        exact ⟨by simp, by simp [norm], by dsimp; grind⟩
      · have h := twice t s f recurrence nz _ _ (ih (parent n) (smaller n (by omega)))
        dsimp only
        split
        · rw [show 2*parent n = n+1 by simp [parent, *]; omega] at h
          exact previous t s f recurrence unit n _ h
        · split
          · have u := advance t s f recurrence unit _ _ h
            rw [show 2*parent n + 1 = n by simp [parent, *]; omega] at u
            exact u
          · rw [show 2*parent n = n by simp [parent, *]; omega] at h
            exact h

#print axioms inverse
#print axioms normNext
#print axioms normBack
#print axioms retreat
#print axioms smaller
#print axioms twice
#print axioms advance
#print axioms previous
#print axioms correct
end SignedShift
