import Std

/-!
# Delaying lexical origins in column plans

A closed scalar can still be one arm of a structured join. In an item
context a forwarded item has priority over the ordinary layout decision.
An unbounded leaf may use its first source even outside an item context.
-/
namespace Yulang.DelayedOrigins

variable {α β : Type}

/-- The argument order is the visitor's order, including aliases. -/
def first (lookup : Nat → Option α) : List Nat → Option α
  | [] => none
  | i :: rest =>
    match lookup i with
    | some a => some a
    | none => first lookup rest

theorem first_append (lookup : Nat → Option α) (xs ys : List Nat) :
    first lookup (xs ++ ys) =
      match first lookup xs with
      | some a => some a
      | none => first lookup ys := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases h : lookup i <;> simp [first, h, ih]

structure Leaf where
  item : Bool
  structured : Bool
  bounded : Bool
  sources : List Nat

def Leaf.needs (p : Leaf) := (p.item && p.structured) || !p.bounded

/-- 'forward' checks the first origin and the independent producers.
    'fixed' may include a failure or projection of a structured type. -/
def Leaf.plan (p : Leaf) (origin : Option α) (forward : Option α → Bool)
    (itemPlan fixed : β) (fallback : Option α → β) : β :=
  if p.item && p.structured && forward origin then itemPlan
  else if p.bounded then fixed
  else fallback origin

theorem defer (p : Leaf) (ready : Bool) (lookup : Nat → Option α)
    (forward : Option α → Bool) (itemPlan fixed : β) (fallback : Option α → β) :
    p.plan (if ready || p.needs then first lookup p.sources else none)
        forward itemPlan fixed fallback =
      p.plan (first lookup p.sources) forward itemPlan fixed fallback := by
  cases p with
  | mk item structured bounded sources =>
    cases item <;> cases structured <;> cases bounded <;>
      simp [Leaf.needs, Leaf.plan]

/-- Count new expansions on the visited leaves, including a prefix
    terminated by an early failure. A mapper may have populated the
    table before the first leaf. -/
def expansions (ready : Bool) : List Leaf → Nat
  | [] => 0
  | p :: ps =>
    (if !ready && p.needs then 1 else 0) + expansions (ready || p.needs) ps

theorem expansions_exact (ready : Bool) (ps : List Leaf) :
    expansions ready ps = if !ready && ps.any Leaf.needs then 1 else 0 := by
  induction ps generalizing ready with
  | nil => simp [expansions]
  | cons p ps ih =>
    cases ready <;> cases h : p.needs <;> simp [expansions, h, ih]

end Yulang.DelayedOrigins
