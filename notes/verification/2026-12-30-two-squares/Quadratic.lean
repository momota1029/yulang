import Std

namespace Quadratic

def norm (p q u v : Int) := v*v + p*u*v - q*u*u

-- uX + v denotes the remainder of a power of X, with X² = pX + q.
theorem squared (p q u v : Int) :
    norm p q (p*u*u + 2*u*v) (q*u*u + v*v) = norm p q u v * norm p q u v := by
  unfold norm
  grind

theorem advance (p q u v : Int) :
    norm p q (p*u+v) (q*u) = (-q)*norm p q u v := by
  unfold norm
  grind

theorem recover (p q u v k : Int) (value : norm p q u v = k) (sign : p*p = 1) :
    p*(u*u + 2*(k + q*u*u - v*v)) = p*u*u + 2*u*v := by
  unfold norm at value
  grind

theorem bit (p q u v k : Int) (value : norm p q u v = k) (sign : p*p = 1) :
    let z := u*u + 2*(k + q*u*u - v*v)
    let w := v*v + q*u*u
    (z+w, q*p*z) = (p*(p*u*u + 2*u*v) + (q*u*u+v*v), q*(p*u*u + 2*u*v)) := by
  dsimp
  unfold norm at value
  apply Prod.ext <;> dsimp <;> grind

theorem doubleValue (s : Nat → Int) (p q : Int)
    (eq : ∀ i, s (i+2) = p*s (i+1) + q*s i)
    (n : Nat) (u v : Int) (h : ∀ i, s (i+n) = u*s (i+1)+v*s i) :
    ∀ i, s (i+(2*n)) = (p*u*u + 2*u*v)*s (i+1) + (q*u*u+v*v)*s i := by
  intro i
  rw [show i+(2*n) = i+n+n by omega, h (i+n),
      show i+n+1 = i+1+n by omega, h (i+1), h i, eq i]
  grind

#print axioms squared
#print axioms advance
#print axioms recover
#print axioms bit
#print axioms doubleValue
end Quadratic
