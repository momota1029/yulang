import Yulang.DemandDecompose
import Yulang.DemandPlan

/-!
# Choosing constructor demands without materializing a Cartesian product

A union suspends both alternatives. At an intersection the continuation
receives the componentwise meet of one complete choice from each side.
A consumer may stop after one successful path. Exhausting the search can
still explore exponentially many choices.
-/

namespace Yulang.Demand

open SignedStructural
open Inference (Comp)

variable {d : Nat} {K : Type}
local notation "M" => model d K
local notation "C" => Comp M
local notation "T" => Ty d K

def choosePair : T → (T × T → Plan C) → Plan C
  | .top, k => k (.top, .top)
  | .pair a b, k => k (a, b)
  | .union a b, k => .fork fun left => if left then choosePair a k else choosePair b k
  | .inter a b, k =>
    choosePair a fun p => choosePair b fun q => k (.inter p.1 q.1, .inter p.2 q.2)
  | _, _ => .no

def chooseTag (l : Nat) : T → (T → Plan C) → Plan C
  | .top, k => k .top
  | .variant j t, k => if l = j then k t else .no
  | .union a b, k => .fork fun left => if left then chooseTag l a k else chooseTag l b k
  | .inter a b, k => chooseTag l a fun p => chooseTag l b fun q => k (.inter p q)
  | _, _ => .no

private theorem exists_combine {α : Type} (xs ys : List α) (f : α → α → α) (R : α → Prop) :
    (∃ p ∈ xs, ∃ q ∈ ys, R (f p q)) ↔
    ∃ z ∈ xs.flatMap (fun p => ys.map (f p)), R z := by
  constructor
  · rintro ⟨p, hp, q, hq, ok⟩
    exact ⟨f p q, List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨q, hq, rfl⟩⟩, ok⟩
  · rintro ⟨z, hz, ok⟩
    obtain ⟨p, hp, mem⟩ := List.mem_flatMap.mp hz
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp mem
    exact ⟨p, hp, q, hq, ok⟩

theorem choosePair_iff {E : Env C} (t : T) (k : T × T → Plan C) :
    Plan.Holds E (choosePair t k) ↔ ∃ p ∈ pairOptions t, Plan.Holds E (k p) := by
  induction t generalizing k with
  | union a b ha hb =>
    rw [choosePair, Plan.fork_iff, pairOptions]
    simp only [ite_true, Bool.false_eq_true, ite_false, ha, hb, List.mem_append, or_and_right, exists_or]
  | inter a b ha hb =>
    simp only [choosePair, ha, hb, pairOptions]
    exact exists_combine (pairOptions a) (pairOptions b)
      (fun p q => (.inter p.1 q.1, .inter p.2 q.2)) (fun z => Plan.Holds E (k z))
  | _ => simp [choosePair, pairOptions]

theorem chooseTag_iff {E : Env C} (l : Nat) (t : T) (k : T → Plan C) :
    Plan.Holds E (chooseTag l t k) ↔ ∃ p ∈ tagOptions l t, Plan.Holds E (k p) := by
  induction t generalizing k with
  | variant j a => by_cases same : l = j <;> simp [chooseTag, tagOptions, same]
  | union a b ha hb =>
    rw [chooseTag, Plan.fork_iff, tagOptions]
    simp only [ite_true, Bool.false_eq_true, ite_false, ha, hb, List.mem_append, or_and_right, exists_or]
  | inter a b ha hb =>
    simp only [chooseTag, ha, hb, tagOptions]
    exact exists_combine (tagOptions l a) (tagOptions l b) .inter (fun z => Plan.Holds E (k z))
  | _ => simp [chooseTag, tagOptions]

end Yulang.Demand
