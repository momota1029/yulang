import Std.Data.TreeMap.Lemmas
import Yulang.DemandPorts

/-!
# Previously imposed upper tests on registers

A persistent tree groups tests by register and a bounded prefix of the
target. Membership compares only one bucket, using structural equality of finite types and signed rows.
The assumptions belong to one path. A hit justifies a test under those
assumptions, without claiming that the test holds on another path.
-/

namespace Yulang.Demand.Interface.Dag

open Inference (Comp)
open SignedStructural

inductive Need (d : Nat) (K : Type) where
  | value (t : Ty d K)
  | row (r : Directed.Row d K)

variable {d : Nat} {K : Type}

def Need.Holds (c : Comp (model d K)) : Need d K → Prop
  | .value t => Subtype c.1 t
  | .row r => RowLe c.2 r

-- A fixed depth keeps a miss on a large target independent of the size
-- of its uninspected subtrees. Concrete row keys need no hash instance.
-- A collision only changes the length of the equality scan.
private def shape : Nat → Ty d K → UInt64
  | 0, _ => 0
  | _ + 1, .base b => match b with
    | .int => 1 | .str => 2 | .bool => 3 | .unit => 4 | .rat => 5 | .float => 6
  | _ + 1, .bottom => 7
  | _ + 1, .top => 8
  | _ + 1, .emptyRecord => 9
  | n + 1, .union x y => mixHash 10 (mixHash (shape n x) (shape n y))
  | n + 1, .inter x y => mixHash 11 (mixHash (shape n x) (shape n y))
  | n + 1, .pair x y => mixHash 12 (mixHash (shape n x) (shape n y))
  | n + 1, .arrow x _ y _ => mixHash 13 (mixHash (shape n x) (shape n y))
  | n + 1, .record l x y => mixHash (mixHash 14 (hash l)) (mixHash (shape n x) (shape n y))
  | n + 1, .variant l x => mixHash (mixHash 15 (hash l)) (shape n x)

private def bucket : Need d K → Nat
  | .value t => 2 + (shape 3 t).toNat
  | .row [] => 0
  | .row (_ :: _) => 1

attribute [local instance] lexOrd

structure Seen (d : Nat) (K : Type) where
  private table : Std.TreeMap (Nat × Nat) (List (Need d K)) := ∅

namespace Seen

local notation "C" => Comp (model d K)

-- Reuse the type equality from StructuralDecisions. Keep the equality
-- instance for this particular collection local to the implementation.
local instance [DecidableEq K] : DecidableEq (Need d K)
  | .value a, .value b => decidable_of_iff (a = b) (Need.value.injEq ..).symm.to_iff
  | .row a, .row b => decidable_of_iff (a = b) (Need.row.injEq ..).symm.to_iff
  | .value _, .row _ | .row _, .value _ => isFalse (fun h => nomatch h)

def empty : Seen d K := {}

def has [DecidableEq K] (s : Seen d K) (i : Nat) (x : Need d K) : Bool :=
  (s.table.getD (i, bucket x) []).contains x

def add (s : Seen d K) (i : Nat) (x : Need d K) : Seen d K :=
  ⟨s.table.alter (i, bucket x) fun old => some (x :: old.getD [])⟩

def Holds (v : Nat → C) (s : Seen d K) : Prop :=
  ∀ i x, x ∈ s.table.getD (i, bucket x) [] → Need.Holds (v i) x

private theorem mem_add (s : Seen d K) (i : Nat) (x : Need d K) (j : Nat) (y : Need d K) :
    y ∈ (s.add i x).table.getD (j, bucket y) [] ↔ (j = i ∧ y = x) ∨ y ∈ s.table.getD (j, bucket y) [] := by
  rw [add, Std.TreeMap.getD_alter]
  by_cases eq : (i, bucket x) = (j, bucket y)
  · obtain ⟨rfl, same⟩ := Prod.mk.inj eq
    simp [same, Std.TreeMap.getD_eq_getD_getElem?]
  · have ne : ¬ (j = i ∧ y = x) := by rintro ⟨rfl, rfl⟩; contradiction
    rw [ite_eq_right (mt Std.compare_eq_iff_eq.mp eq), or_iff_right ne]

theorem empty_holds (v : Nat → C) : Holds v empty := by
  intro i x
  simp [empty]

theorem get [DecidableEq K] {v : Nat → C} {s : Seen d K} {i : Nat} {x : Need d K}
    (h : Holds v s) (hit : s.has i x = true) : Need.Holds (v i) x :=
  h i x (List.contains_iff_mem.mp hit)

theorem add_iff (v : Nat → C) (s : Seen d K) (i : Nat) (x : Need d K) :
    Holds v (s.add i x) ↔ Holds v s ∧ Need.Holds (v i) x := by
  constructor
  · intro h
    exact ⟨fun j y old => h j y ((mem_add ..).mpr (.inr old)),
      h i x ((mem_add ..).mpr (.inl ⟨rfl, rfl⟩))⟩
  · rintro ⟨old, new⟩ j y mem
    rcases (mem_add ..).mp mem with ⟨rfl, rfl⟩ | h
    · exact new
    · exact old _ _ h

variable [DecidableEq K]

theorem has_add_iff (s : Seen d K) (i : Nat) (x : Need d K) (j : Nat) (y : Need d K) :
    (s.add i x).has j y = true ↔ (j = i ∧ y = x) ∨ s.has j y = true := by
  simp only [has, List.contains_iff_mem, mem_add]

theorem has_add (s : Seen d K) (i : Nat) (x : Need d K) :
    (s.add i x).has i x = true :=
  (has_add_iff ..).mpr (.inl ⟨rfl, rfl⟩)

theorem has_mono {s : Seen d K} {i j : Nat} {x y : Need d K} (hit : s.has i x = true) :
    (s.add j y).has i x = true :=
  (has_add_iff ..).mpr (.inr hit)

theorem has_empty (i : Nat) (x : Need d K) : (empty : Seen d K).has i x = false := by
  simp [has, empty]

end Seen
end Yulang.Demand.Interface.Dag
