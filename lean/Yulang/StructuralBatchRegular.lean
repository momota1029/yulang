import Yulang.StructuralBatch

/-!
# Closure of record-free polar comparisons

Unions at producer positions and intersections at consumer positions
split into mandatory children. After this step a regular family has
only simple heads. Constructor decomposition preserves the condition,
reversing the sign on arrow arguments.
-/

namespace Yulang.StructuralDecisions.Batch

open SignedStructural

variable {d : Nat} {K : Type u}
local notation "T" => Ty d K
local notation "R" => Directed.Row d K

def Regular (pol : Bool) : T → Prop
  | .union x y => pol = true ∧ Regular pol x ∧ Regular pol y
  | .inter x y => pol = false ∧ Regular pol x ∧ Regular pol y
  | .pair x y => Regular pol x ∧ Regular pol y
  | .variant _ x => Regular pol x
  | .arrow x _ y _ => Regular (!pol) x ∧ Regular pol y
  | .record .. | .emptyRecord => False
  | _ => True

def All (pol : Bool) (xs : List T) := ∀ x ∈ xs, Regular pol x

variable {pol : Bool}

private theorem all_frontAcc {t : T} {xs : List T} (h : Regular pol t)
    (tail : All pol xs ∧ xs.all (simple pol) = true) :
    All pol (frontAcc pol t xs) ∧ (frontAcc pol t xs).all (simple pol) = true := by
  induction t generalizing xs with
  | union x y l r | inter x y l r =>
    obtain ⟨rfl, hx, hy⟩ := h
    exact l hx (r hy tail)
  | record | emptyRecord => exact False.elim h
  | _ =>
    cases pol <;> simp only [frontAcc, All, List.forall_mem_cons, List.all_cons,
      simple, Bool.not_false, Bool.true_and] <;> first
      | exact tail
      | exact ⟨⟨h, tail.1⟩, tail.2⟩

theorem all_front {xs : List T} (h : All pol xs) :
    All pol (front pol xs) ∧ (front pol xs).all (simple pol) = true := by
  induction xs with
  | nil => simp [All, front]
  | cons x xs ih =>
    obtain ⟨hx, rest⟩ := List.forall_mem_cons.mp h
    exact all_frontAcc hx (ih rest)

theorem all_pair {ps : List (T × T)} (h : All pol (Shape.pair ps).unpack) :
    All pol (ps.map Prod.fst) ∧ All pol (ps.map Prod.snd) := by
  simpa only [All, Shape.unpack, List.forall_mem_map, Regular, forall_and] using h

theorem all_tag {i : Nat} {xs : List T} (h : All pol (Shape.tag i xs).unpack) :
    All pol xs := by
  simpa only [All, Shape.unpack, List.forall_mem_map, Regular] using h

theorem all_arrow {ps : List (T × R × T × R)} (h : All pol (Shape.arrow ps).unpack) :
    All (!pol) (ps.map Prod.fst) ∧ All pol (ps.map fun z => z.2.2.1) := by
  simpa only [All, Shape.unpack, List.forall_mem_map, Regular, forall_and] using h

end Yulang.StructuralDecisions.Batch
