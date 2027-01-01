import Std

/-! Doubling on natural multiples of a two-sided unit. No commutativity,
    no simultaneous distributivity and no injectivity of the map from ℕ. -/
namespace FibSeed

structure NearRing (R : Type) where
  zero : R
  e : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  neg_add : ∀ x, add (neg x) x = zero
  add_neg : ∀ x, add x (neg x) = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  unit_mul : ∀ x, mul e x = x
  mul_unit : ∀ x, mul x e = x
  distrib : (∀ x y z, mul x (add y z) = add (mul x y) (mul x z)) ∨
            (∀ x y z, mul (add x y) z = add (mul x z) (mul y z))

variable {R : Type} (r : NearRing R)

def copies : Nat → R
  | 0 => r.zero
  | n+1 => r.add (copies n) r.e

theorem additive (m n : Nat) :
    r.add (copies r m) (copies r n) = copies r (m+n) := by
  induction n with
  | zero => exact r.add_zero _
  | succ n ih => rw [copies, ← r.assoc, ih]; rfl

theorem cancel (x : R) (h : r.add x x = x) : x = r.zero := by
  have t := congrArg (r.add (r.neg x)) h
  rwa [← r.assoc, r.neg_add, r.zero_add] at t

theorem multiplicative (m n : Nat) :
    r.mul (copies r m) (copies r n) = copies r (m*n) := by
  rcases r.distrib with h | h
  · induction n with
    | zero =>
      rw [Nat.mul_zero, copies]
      apply cancel
      rw [← h, r.zero_add]
    | succ n ih =>
      rw [copies, h, r.mul_unit, ih, additive, Nat.mul_succ]
  · induction m with
    | zero =>
      rw [Nat.zero_mul, copies]
      apply cancel
      rw [← h, r.zero_add]
    | succ m ih =>
      rw [copies, h, r.unit_mul, ih, additive, Nat.succ_mul]

/-- The pair at n is (F(n+1), F(n)), starting at (1,0). -/
def pair : Nat → Nat × Nat
  | 0 => (1, 0)
  | n+1 => let (a, b) := pair n; (a+b, a)

theorem natural (n : Nat) :
    pair (2*n+1) =
      let (a, b) := pair n
      (a * (a + 2*b), a*a + b*b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*n.succ+1 = (2*n+1)+1+1 by omega, pair, pair, ih, pair.eq_2 n]
    cases pair n
    dsimp only
    congr 1 <;> grind

def seed (n : Nat) := (copies r (pair n).1, copies r (pair n).2)

theorem first : seed r 0 = (r.e, r.zero) := by
  simp only [seed, pair, copies, r.zero_add]

theorem step (n : Nat) : seed r (n+1) =
    (r.add (seed r n).1 (seed r n).2, (seed r n).1) := by
  simp only [seed, pair, additive]

def double (p : R × R) :=
  let (a, b) := p
  (r.mul a (r.add a (r.mul (copies r 2) b)), r.add (r.mul a a) (r.mul b b))

theorem doubling (n : Nat) : double r (seed r n) = seed r (2*n+1) := by
  simp only [double, seed, natural, multiplicative, additive]

#print axioms additive
#print axioms cancel
#print axioms multiplicative
#print axioms natural
#print axioms first
#print axioms step
#print axioms doubling
end FibSeed

/-! Without a multiplicative unit, one may still double the natural
    coefficients, then apply them to a single additive seed. -/
namespace SingleSeed
open FibSeed

variable {A : Type} (plus : A → A → A) (zero x : A)

def copiesOf : Nat → A
  | 0 => zero
  | n+1 => plus (copiesOf n) x

def atIndex (n : Nat) :=
  (copiesOf plus zero x (pair n).1, copiesOf plus zero x (pair n).2)

theorem recurrence (assoc : ∀ a b c, plus (plus a b) c = plus a (plus b c))
    (left : ∀ a, plus zero a = a) (right : ∀ a, plus a zero = a) :
    atIndex plus zero x 0 = (x, zero) ∧
    ∀ n, atIndex plus zero x (n+1) =
      let p := atIndex plus zero x n
      (plus p.1 p.2, p.1) := by
  have add (m k : Nat) :
      plus (copiesOf plus zero x m) (copiesOf plus zero x k) = copiesOf plus zero x (m+k) := by
    induction k with
    | zero => exact right _
    | succ k ih => rw [copiesOf, ← assoc, ih]; rfl
  constructor
  · simp only [atIndex, pair, copiesOf, left]
  · intro n; simp only [atIndex, pair, add]

-- At (2,0) the familiar polynomial gives (4,4), not (2,2).
theorem arbitrarySeedFails :
    let a := 2
    let b := 0
    (a*(a+2*b), a*a+b*b) ≠ atIndex Nat.add 0 2 1 := by decide

#print axioms recurrence
#print axioms arbitrarySeedFails
end SingleSeed
