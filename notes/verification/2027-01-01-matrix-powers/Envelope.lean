import Std

/-! Entry states in the checked path of series/power.rs. Boxes are arbitrary
    predicates. Soundness of the concrete interval operations and of the
    straight-line verifier are separate obligations. -/
namespace Envelope

variable {S : Type} (f : S → S)

def iterate : Nat → S → S
  | 0, x => x
  | n+1, x => iterate n (f x)

private theorem add (p n : Nat) (x : S) :
    iterate f (p + n) x = iterate f p (iterate f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (f x)

def Covers (x : S) (p : Nat) (box : S → Prop) : Prop :=
  ∀ i, i < p → box (iterate f i x)

/-- Both halves must use the same old box. -/
def Encloses (p : Nat) (old next : S → Prop) : Prop :=
  ∀ y, old y → next y ∧ next (iterate f p y)

theorem double {x : S} {p : Nat} {old next : S → Prop}
    (prior : Covers f x p old) (grow : Encloses f p old next) :
    Covers f x (p * 2) next := by
  intro i hi
  by_cases left : i < p
  · exact (grow _ (prior i left)).1
  · have image := (grow _ (prior (i - p) (by omega))).2
    rw [← add, Nat.add_sub_of_le (Nat.le_of_not_gt left)] at image
    exact image

variable (x : S) (box : Nat → S → Prop) (initial : box 0 x)
include initial

theorem geometric (k : Nat)
    (grow : ∀ j, j < k → Encloses f (2^j) (box j) (box (j+1))) :
    Covers f x (2^k) (box k) := by
  induction k with
  | zero =>
    intro i hi
    have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    exact initial
  | succ k ih =>
    rw [Nat.pow_succ]
    exact double f (ih fun j hj => grow j (by omega)) (grow k (by omega))

/-- An exact power of two needs no extra doubling. The verifier checks
    the body at each entry, excluding the state after the last update. -/
theorem safeEntries (k count : Nat) (enough : count ≤ 2^k)
    (grow : ∀ j, j < k → Encloses f (2^j) (box j) (box (j+1)))
    (safe : S → Prop) (verify : ∀ y, box k y → safe y) :
    ∀ i, i < count → safe (iterate f i x) := by
  intro i hi
  exact verify _ (geometric f x box initial k grow i (Nat.lt_of_lt_of_le hi enough))

#print axioms double
#print axioms geometric
#print axioms safeEntries
end Envelope
