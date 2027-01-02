import Yulang.Binary64

/-!
# Inclusive comparisons in the standard Prelude (§3.1)

The two operands are evaluated in order and bound to values. The second
test is lazy. For floating-point operands, interpret the bit patterns in
Binary64 before ordering their values. No decimal rounding is performed
here. This models the resolved primitive comparisons and their composition.
-/
namespace Yulang.InclusiveComparisons

open Binary64

/-- §3.1. Negate the resolved equality on the two evaluated operands. -/
def unequal (equal : α → β → Bool) (x : α) (y : β) := !(equal x y)

theorem unequal_iff (equal : α → β → Bool) (x : α) (y : β) :
    unequal equal x y = true ↔ equal x y = false := by
  simp [unequal]

def inclusive (strict equal : α → α → Bool) (x y : α) : Bool :=
  if strict x y then true else equal x y

theorem inclusive_iff (strict equal : α → α → Bool) (x y : α) :
    inclusive strict equal x y = true ↔ strict x y = true ∨ equal x y = true := by
  cases h : strict x y <;> simp [inclusive, h]

/-- The two argument computations can change the state independently. -/
def applyBoth (strict equal : α → α → Bool) (left right : StateM σ α) : StateM σ Bool := do
  let x ← left
  let y ← right
  return inclusive strict equal x y

theorem once (strict equal : α → α → Bool) (left right : StateM σ α)
    (start middle finish : σ) (x y : α)
    (l : left.run start = (x, middle)) (r : right.run middle = (y, finish)) :
    (applyBoth strict equal left right).run start =
      (strict x y || equal x y, finish) := by
  change (inclusive strict equal (left.run start).1 (right.run (left.run start).2).1,
    (right.run (left.run start).2).2) = _
  simp [l, r, inclusive]

theorem int_iff (x y : Int) :
    inclusive (fun a b => decide (a < b)) (fun a b => decide (a = b)) x y = true ↔
      x ≤ y := by
  rw [inclusive_iff]
  simp only [decide_eq_true_eq]
  omega

def before : Number → Number → Bool
  | .finite a, .finite b => decide (a < b)
  | .infinite s, .finite _ => s
  | .finite _, .infinite s => !s
  | .infinite a, .infinite b => a && !b

def atMost : Number → Number → Prop
  | .finite a, .finite b => a ≤ b
  | .infinite s, b => s = true ∨ b = Number.infinite s
  | .finite _, .infinite s => s = false

def ltCheck (x y : Value) : Bool :=
  match number x, number y with
  | some a, some b => before a b
  | _, _ => false

def le (x y : Value) := inclusive ltCheck eqCheck x y

def ge (x y : Value) := inclusive (fun a b => ltCheck b a) eqCheck x y

theorem le_iff (x y : Value) :
    le x y = true ↔ ∃ a b, number x = some a ∧ number y = some b ∧ atMost a b := by
  unfold le
  rw [inclusive_iff]
  unfold ltCheck eqCheck
  cases number x with
  | none => simp
  | some a =>
    cases number y with
    | none => simp
    | some b =>
      cases a with
      | finite m =>
        cases b with
        | finite n => simp [before, atMost]; omega
        | infinite s => cases s <;> simp [before, atMost]
      | infinite s =>
        cases b with
        | finite _ => cases s <;> simp [before, atMost]
        | infinite t => cases s <;> cases t <;> simp [before, atMost]

theorem ge_eq (x y : Value) : ge x y = le y x := by
  have e : eqCheck x y = eqCheck y x := by
    unfold eqCheck
    cases number x <;> cases number y <;> simp [eq_comm]
  simp [ge, le, inclusive, e]

theorem nan_left (x y : Value) (h : IsNaN x) : le x y = false ∧ ge x y = false := by
  rw [ge_eq]
  simp [← Bool.not_eq_true, le_iff, (number_none_iff _).mpr h]

theorem nan_right (x y : Value) (h : IsNaN y) : le x y = false ∧ ge x y = false := by
  rw [ge_eq, ← ge_eq y x]
  exact (nan_left y x h).symm

theorem reflexive (x : Value) : le x x = true ↔ ¬ IsNaN x := by
  constructor
  · intro ok nan
    simp [(nan_left x x nan).1] at ok
  · intro h
    exact (inclusive_iff _ _ _ _).mpr (.inr ((reflexive_iff_not_nan _).mpr h))

theorem zeros (a b : Bool) : le (zero a) (zero b) = true ∧ ge (zero a) (zero b) = true := by
  rw [ge_eq]
  constructor <;> exact (inclusive_iff _ _ _ _).mpr (.inr (signed_zeros_match ..))

end Yulang.InclusiveComparisons
