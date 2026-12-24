import Std

/-! §§4.2 and 6.1. Kinds and prefixes of resolved applications.
A head is a declaration identity or a quantified parameter. A type alias
has already expanded. No variance rule is inferred from an unknown head. -/
namespace Yulang.TypeConstructors

inductive Kind where
  | value
  | row
  | arrow (domain codomain : Kind)
  deriving DecidableEq

def step : Kind → Kind → Option Kind
  | .arrow input output, actual => if input = actual then some output else none
  | _, _ => none

def applyKinds (head : Kind) : List Kind → Option Kind
  | [] => some head
  | a :: args => (step head a).bind fun k => applyKinds k args

theorem append (k : Kind) (xs ys : List Kind) :
    applyKinds k (xs ++ ys) = (applyKinds k xs).bind (fun j => applyKinds j ys) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, applyKinds]
    cases step k x with
    | none => rfl
    | some j => exact ih j

variable {A B : Type}

-- Recover exactly the already supplied arguments, keeping their order.
def split (n : Nat) (args : List A) : Option (List A × List A) :=
  if n ≤ args.length then some (args.take (args.length - n), args.drop (args.length - n))
  else none

theorem recover (xs ys : List A) :
    split ys.length (xs ++ ys) = some (xs, ys) := by
  simp [split]

theorem unique {xs ys us vs : List A} (same : xs ++ ys = us ++ vs)
    (arity : ys.length = vs.length) : xs = us ∧ ys = vs := by
  have eq := recover xs ys
  rw [same, arity, recover] at eq
  exact Prod.mk.inj (Option.some.inj eq.symm)

inductive Expr (H : Type) where
  | name (head : H)
  | app (fn arg : Expr H)

def infer (env : A → Kind) : Expr A → Option Kind
  | .name h => some (env h)
  | .app f x => do step (← infer env f) (← infer env x)

def subst (f : A → Expr B) : Expr A → Expr B
  | .name h => f h
  | .app g x => .app (subst f g) (subst f x)

-- A variable may be replaced by a partially applied constructor.
theorem substitution (src : A → Kind) (dst : B → Kind) (f : A → Expr B)
    (ok : ∀ h, infer dst (f h) = some (src h)) (t : Expr A) :
    infer dst (subst f t) = infer src t := by
  induction t with
  | name h => exact ok h
  | app g x hg hx => simp only [subst, infer, hg, hx]

-- All alternatives of a nominal type use one substitution, even when
-- a field only occurs in one of them. Selecting a tag cannot change
-- the kind of a field, nor does specialization change the tag order.
theorem payload (src : A → Kind) (dst : B → Kind) (f : A → Expr B)
    (ok : ∀ h, infer dst (f h) = some (src h))
    (cases : List (List (Expr A))) (tag : Nat) :
    ((cases.map (List.map (subst f)))[tag]?).map (List.map (infer dst)) =
      cases[tag]?.map (List.map (infer src)) := by
  simp only [List.getElem?_map, Option.map_map, Function.comp_def, List.map_map]
  simp only [substitution src dst f ok]

-- A receiver-free member uses the resolved result's head and *all*
-- supplied arguments before its trailing parameters as its dictionary key.
-- The candidate table already incorporates visibility and uniqueness.
def select (table : A → List B → Option Nat) (arity : Nat) :
    Option (A × List B) → Option Nat
  | none => none
  | some (h, args) => (split arity args).bind fun p => table h p.1

theorem result_dispatch (table : A → List B → Option Nat) (h : A)
    (fixed args : List B) :
    select table args.length (some (h, fixed ++ args)) = table h fixed := by
  simp [select, recover]

theorem unresolved (table : A → List B → Option Nat) (n : Nat) :
    select table n none = none := rfl

end Yulang.TypeConstructors
