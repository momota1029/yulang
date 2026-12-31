import Std.Data.TreeMap.Lemmas
import Yulang.DemandForm

/-!
# Reading the local environment of a symbolic summary

The first entries refer to parameters in de Bruijn order. A captured
monomorphic computation supplies a constant port, while an unknown
entry stays unknown. A handler continuation binds a pure arrow and
keeps the action's signed effects in its result.
-/
namespace Yulang.Demand.Interface

open Inference (Comp)
open RecursiveEffects SignedStructural

inductive Local (ι : Type) (d : Nat) (K : Type) where
  | data (p : Port ι d K)
  | resume (a : Comp (model d K)) (result : Port ι d K)

/-- Store inner binders by absolute level. Each push leaves all old
keys intact. A reference to a parameter crosses the whole block of
inner binders in one subtraction. -/
structure Table (ι : Type) (d : Nat) (K : Type) where
  outer : Nat → Option (Local ι d K)
  depth : Nat
  inner : Std.TreeMap Nat (Option (Local ι d K))

variable {ι K Op : Type} {d n : Nat}
local notation "M" => model d K
local notation "C" => Comp M

def Local.read [DecidableEq K] (v : ι → C) : Local ι d K → C
  | .data p => p.read v
  | .resume a result => Comp.pure M (Comp.arrow M a (result.read v))

namespace Table

def get (tbl : Table ι d K) (i : Nat) : Option (Local ι d K) :=
  if i < tbl.depth then tbl.inner[tbl.depth - (i+1)]?.join
  else tbl.outer (i - tbl.depth)

def push (tbl : Table ι d K) (x : Option (Local ι d K)) : Table ι d K :=
  ⟨tbl.outer, tbl.depth + 1, tbl.inner.insert tbl.depth x⟩

theorem get_push (tbl : Table ι d K) (x : Option (Local ι d K)) (i : Nat) :
    (tbl.push x).get (i+1) = tbl.get i := by
  simp only [get, push, Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub]
  split
  · rename_i lt
    rw [Std.TreeMap.getElem?_insert, ite_eq_right]
    intro h
    have := Std.LawfulEqCmp.eq_of_compare h
    omega
  · rfl

def start (n : Nat) (ctx : Locals C) : Table (Fin n) d K :=
  let outer := fun i =>
    if h : i < n then
      some (Local.data ⟨.slot ⟨i, h⟩, .slot ⟨i, h⟩⟩)
    else ctx[i - n]?.join.map fun c => .data (Port.constant c)
  ⟨outer, 0, ∅⟩

variable [DecidableEq K] {Γ : List (Binding (model d K) Op K (Fin d))}

/-- Every known entry must denote the same monomorphic computation
as the corresponding concrete binding. -/
def Agrees (v : ι → C) (tbl : Table ι d K) (Γ : List (Binding M Op K (Fin d))) : Prop :=
  ∀ (i : Nat) (w : Local ι d K), tbl.get i = some w → Γ[i]? = some (.mono (w.read v))

theorem Agrees.push {v : ι → C} {tbl : Table ι d K} (h : Agrees v tbl Γ)
    {x : Option (Local ι d K)} {b : Binding M Op K (Fin d)}
    (head : ∀ w, x = some w → b = .mono (w.read v)) :
    Agrees v (tbl.push x) (b :: Γ) := by
  rintro (_ | i) w found
  · simp only [get, Table.push, Nat.zero_lt_succ, ite_true, Nat.add_sub_cancel,
      Std.TreeMap.getElem?_insert_self, Option.join_some] at found
    exact congrArg some (head w found)
  · rw [get_push] at found
    exact h i w found

theorem start_agrees {ctx : Locals C} (v : Fin n → C) (h : Matches ctx Γ) :
    Agrees v (start n ctx) (((List.ofFn v).map Binding.mono) ++ Γ) := by
  intro i w found
  simp only [get, start, Nat.not_lt_zero, ite_false, Nat.sub_zero] at found
  split at found
  · rename_i hi
    cases found
    rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map,
      List.getElem?_ofFn, dite_eq_left hi]
    rfl
  · rename_i hi
    obtain ⟨c, get, rfl⟩ := Option.map_eq_some_iff.mp found
    rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt hi),
      List.length_map, List.length_ofFn]
    exact h _ c (Option.join_eq_some_iff.mp get)

end Table
end Yulang.Demand.Interface
