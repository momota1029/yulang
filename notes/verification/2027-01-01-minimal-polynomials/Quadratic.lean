import Std

/-! Coefficients for X² = t X + s. A shift by n on any sequence satisfying
    this recurrence is represented by u X + v, with stored norm d.
    The bit update uses truncating integer division, including negative t.
    Extraction of the recurrence and bounds on storage are external. -/
namespace QuadraticShift

def norm (t s u v : Int) := v*v + t*u*v - s*u*u

theorem squared (t s u v : Int) :
    norm t s (t*(u*u) + 2*(u*v)) (v*v + s*(u*u)) = norm t s u v * norm t s u v := by
  unfold norm
  grind

theorem advance (t s u v : Int) :
    norm t s (t*u+v) (s*u) = (-s) * norm t s u v := by
  unfold norm
  grind

theorem cross (t s u v d : Int) (nonzero : t ≠ 0) (known : norm t s u v = d) :
    (d - v*v + s*(u*u)).tdiv t = u*v := by
  have exactProduct : d - v*v + s*(u*u) = (u*v)*t := by
    unfold norm at known
    grind
  rw [exactProduct, Int.mul_tdiv_cancel _ nonzero]

structure Pair where
  u : Int
  v : Int
  d : Int

def push (t s : Int) (p : Pair) (bit : Bool) : Pair :=
  let a := p.u * p.u
  let b := p.v * p.v
  let U := t*a + 2 * (p.d - b + s*a).tdiv t
  let V := b + s*a
  if bit then ⟨t*U+V, s*U, -s⟩ else ⟨U, V, 1⟩

variable (t s : Int) (f : Nat → Int)

/-- The norm is a unit. After a square its value is always one. -/
structure Valid (n : Nat) (p : Pair) : Prop where
  value : ∀ i, f (i+n) = p.u * f (i+1) + p.v * f i
  known : norm t s p.u p.v = p.d
  unit : p.d * p.d = 1

theorem first (unit : s*s = 1) : Valid t s f 1 ⟨1, 0, -s⟩ := by
  constructor
  · intro i
    simp
  · simp [norm]
  · dsimp
    grind

theorem bit (recurrence : ∀ i, f (i+2) = t*f (i+1) + s*f i)
    (nonzero : t ≠ 0) (unit : s*s = 1) (n : Nat) (p : Pair)
    (h : Valid t s f n p) (b : Bool) :
    Valid t s f (2*n + b.toNat) (push t s p b) := by
  let U := t*(p.u*p.u) + 2*(p.u*p.v)
  let V := p.v*p.v + s*(p.u*p.u)
  have dbl (i : Nat) : f (i+2*n) = U * f (i+1) + V * f i := by
    rw [show i+2*n = i+n+n by omega, h.value (i+n),
        show i+n+1 = i+1+n by omega, h.value (i+1), h.value i, recurrence i]
    unfold U V
    grind
  have sq : norm t s U V = 1 := by
    unfold U V
    rw [squared, h.known, h.unit]
  unfold push
  dsimp only
  rw [cross _ _ _ _ _ nonzero h.known]
  cases b
  · exact ⟨dbl, sq, rfl⟩
  · change Valid t s f (2*n+1) ⟨t*U+V, s*U, -s⟩
    constructor
    · intro i
      rw [show i+(2*n+1) = i+1+2*n by omega, dbl (i+1), recurrence i]
      dsimp
      grind
    · dsimp
      rw [advance, sq, Int.mul_one]
    · dsimp
      grind

/-- Read the bits after the leading one from most to least significant. -/
theorem bits (recurrence : ∀ i, f (i+2) = t*f (i+1) + s*f i)
    (nonzero : t ≠ 0) (unit : s*s = 1) (bs : List Bool) :
    Valid t s f (bs.foldl (fun n b => 2*n + b.toNat) 1)
      (bs.foldl (push t s) ⟨1, 0, -s⟩) := by
  suffices ∀ n p, Valid t s f n p →
      Valid t s f (bs.foldl (fun k b => 2*k + b.toNat) n)
        (bs.foldl (push t s) p) from this _ _ (first t s f unit)
  induction bs with
  | nil => exact fun _ _ h => h
  | cons b bs ih =>
    intro n p h
    exact ih _ _ (bit t s f recurrence nonzero unit n p h b)

#print axioms squared
#print axioms advance
#print axioms cross
#print axioms first
#print axioms bit
#print axioms bits
end QuadraticShift
