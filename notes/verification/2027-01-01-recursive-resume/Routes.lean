import Std

namespace Routes

variable {S E : Type}
/-- A finite prefix ends at an exit, possibly after traversing cycles. -/
inductive Reaches (step : S → S → Prop) (exit : S → E → Prop) : S → E → Prop
  | done {s e} (h : exit s e) : Reaches step exit s e
  | next {s t e} (h : step s t) (rest : Reaches step exit t e) : Reaches step exit s e

theorem included (step : S → S → Prop) (exit summary : S → E → Prop)
    (seed : ∀ s e, exit s e → summary s e)
    (closed : ∀ s t e, step s t → summary t e → summary s e)
    {s e} (path : Reaches step exit s e) : summary s e := by
  induction path with
  | done h => exact seed _ _ h
  | next h _ ih => exact closed _ _ _ h ih

/-- Constant and countdown-dependent increments, before machine range checks. -/
def increment (a b : Int) : Nat → Int
  | 0 => 0
  | n+1 => increment a b n + a + b * (n+1 : Nat)

theorem batch (a b : Int) (n : Nat) :
    2 * increment a b n = 2 * n * a + b * n * (n+1 : Int) := by
  induction n with
  | zero => simp [increment]
  | succ n ih =>
    simp only [increment, Int.natCast_succ, Int.mul_add, ih]
    grind

/-- If every step has the same sign, intermediate values cannot
    leave the interval checked by the two endpoints. -/
theorem within (f : Nat → Int) (lo hi : Int) (n : Nat)
    (left : lo ≤ f 0 ∧ f 0 ≤ hi) (right : lo ≤ f n ∧ f n ≤ hi)
    (sign : (∀ i, f i ≤ f (i+1)) ∨ (∀ i, f (i+1) ≤ f i))
    (i : Nat) (h : i ≤ n) : lo ≤ f i ∧ f i ≤ hi := by
  have up (g : Nat → Int) (step : ∀ j, g j ≤ g (j+1)) (a b : Nat) (le : a ≤ b) :
      g a ≤ g b := by
    induction le with
    | refl => exact Int.le_refl _
    | step _ ih => exact Int.le_trans ih (step _)
  cases sign with
  | inl pos =>
    have := up f pos 0 i (Nat.zero_le i)
    have := up f pos i n h
    omega
  | inr neg =>
    have dec (j : Nat) : -f j ≤ -f (j+1) := by have := neg j; omega
    have := up (fun j => -f j) dec 0 i (Nat.zero_le i)
    have := up (fun j => -f j) dec i n h
    omega

/-- Expanding a consecutive guard run has the same order as
    accumulating one new identifier per protected parameter. -/
def guards (first : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => guards first n ++ [first+n]

theorem compact (first n : Nat) :
    guards first n = (List.range n).map (first + ·) := by
  induction n with
  | zero => simp [guards]
  | succ n ih => simp [guards, ih, List.range_succ]

#print axioms within
#print axioms compact
#print axioms included
#print axioms batch
end Routes

namespace Routes
/-- A successful partial evaluator may discharge a suspended suffix
    before entering the remainder of the arm. -/
theorem finish {R V A : Type} (suspend : R → V) (run : R → Option V)
    (agrees : ∀ r v, run r = some v → suspend r = v)
    (next : V → A) (r : R) :
    next ((run r).getD (suspend r)) = next (suspend r) := by
  cases h : run r with
  | none => rfl
  | some v => simp [agrees r v h]

#print axioms finish
end Routes

namespace Routes
/-- A declined installation is skipped by lookup but stays at the
    front of the saved suffix for every later resumption. -/
theorem declined {H A : Type} (select : List H → Option H)
    (capture : Option H → List H → A) (h : H) (older : List H) :
    (let saved := h :: older
     capture (select saved.tail) (saved.head (by simp) :: saved.tail)) =
      capture (select older) (h :: older) := by rfl

#print axioms declined
end Routes
