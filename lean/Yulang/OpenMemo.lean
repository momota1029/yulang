import Yulang.OpenCompile

/-!
# Sharing a valuation across open guards

Visit value occurrences in both sides of every pending block. Arrow
rows have their own assignment and contribute no value queries.
Only force a query when the checker reaches the variable.
Lookups outside the collected domain still use the original valuation.
-/

namespace Yulang.OpenGraph

open Inference SignedStructural
variable {m d : Nat} {K : Type u}

local notation "V" => Fin m → Ty d K
local notation "Table" => Std.TreeMap (Fin m) (Thunk (Ty d K))
local notation "T" => TyTerm (Fin m)

private def remember (v : V) (acc : Table) : T → Table
  | .var i => if i ∈ acc then acc else acc.insert i (Thunk.mk fun _ => v i)
  | .union x y | .inter x y | .pair x y | .record _ x y | .arrow x _ y _ =>
      remember v (remember v acc x) y
  | .variant _ x => remember v acc x
  | .base _ | .top | .bottom | .emptyRecord => acc

private def block (v : V) (acc : Table) (j : Job m) : Table :=
  j.right.foldl (remember v) (j.left.foldl (remember v) acc)

private def Accurate (v : V) (acc : Table) : Prop :=
  ∀ i t, acc[i]? = some t → t.get = v i

private theorem remember_accurate (v : V) (acc : Table) (h : Accurate v acc) (t : T) :
    Accurate v (remember v acc t) := by
  induction t generalizing acc with
  | var i =>
    rw [remember]
    split
    · exact h
    intro j a hit
    simp only [Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq] at hit
    split at hit
    · subst j
      rw [← Option.some.inj hit]
      rfl
    · exact h j a hit
  | union x y l r | inter x y l r | pair x y l r | record _ x y l r | arrow x _ y _ l r =>
    exact r _ (l _ h)
  | variant _ x ih => exact ih _ h
  | _ => exact h

private theorem fold_accurate (v : V) {α : Type} (step : Table → α → Table)
    (ok : ∀ acc, Accurate v acc → ∀ x, Accurate v (step acc x))
    (acc : Table) (h : Accurate v acc) (xs : List α) :
    Accurate v (xs.foldl step acc) := by
  induction xs generalizing acc with
  | nil => exact h
  | cons x xs ih => exact ih _ (ok _ h x)

private theorem block_accurate (v : V) (acc : Table) (h : Accurate v acc) (j : Job m) :
    Accurate v (block v acc j) := by
  have keep := fold_accurate v _ (remember_accurate v)
  exact keep _ (keep _ h _) _

/-- Bind this outside the checking loop. The outer fold then runs once.
An empty table returns the original function directly. -/
@[macro_inline] def cache (v : V) (guards : List (Job m)) : V :=
  let table := match guards with
    | [] => (∅ : Table)
    | _ :: _ => guards.foldl (block v) ∅
  if table.isEmpty then v
  else fun i =>
    match table[i]? with
    | some t => t.get
    | none => v i

theorem cache_eq (v : V) (guards : List (Job m)) : cache v guards = v := by
  cases guards with
  | nil => rfl
  | cons j js =>
    have ok := fold_accurate v _ (block_accurate v) ∅ (by simp [Accurate]) (j :: js)
    simp only [cache]
    split
    · rfl
    funext i
    split
    · exact ok _ _ ‹_›
    · rfl

end Yulang.OpenGraph
