import Yulang.DemandConflicts
import Yulang.DemandGrouping

/-!
# Splitting a positive circuit before any choice search

Flatten only the outer conjunction. A disjunction keeps its entire
subtree, including all occurrences in both branches. Supplying a sparse
enumeration of the reachable slots avoids scanning a dense flow table.
-/
namespace Yulang.Demand.Components

open Conflicts SignedStructural
open Inference (Comp)

variable {α : Type}

def flatten : Circuit α → List (Circuit α) → List (Circuit α)
  | .both p q, xs => flatten p (flatten q xs)
  | p, xs => p :: xs

def factors (p : Circuit α) := flatten p []

theorem flatten_eq (p : Circuit α) (xs : List (Circuit α)) :
    flatten p xs = factors p ++ xs := by
  unfold factors
  induction p generalizing xs with
  | both p q hp hq =>
    rw [flatten, flatten, hp, hp (flatten q []), hq xs, List.append_assoc]
  | _ => rfl

theorem factors_both (p q : Circuit α) :
    factors (.both p q) = factors p ++ factors q := flatten_eq p (factors q)

theorem factors_iff (p : Circuit α) (R : α → Prop) :
    (∀ q ∈ factors p, q.Holds R) ↔ p.Holds R := by
  induction p with
  | both p q hp hq => rw [factors_both, List.forall_mem_append, hp, hq, Circuit.Holds]
  | _ => exact List.forall_mem_singleton

def vector (xs : List α) : Vector α xs.length := ⟨xs.toArray, by simp⟩

theorem forall_vector (xs : List α) (P : α → Prop) :
    (∀ i : Fin xs.length, P (vector xs)[i.val]) ↔ ∀ x ∈ xs, P x := by
  simp only [vector, Vector.getElem_mk, List.getElem_toArray]
  constructor
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    exact h ⟨i, hi⟩
  · exact fun h _ => h _ (List.getElem_mem ..)

variable {n : Nat}

def single (i : Fin n) := [i]

theorem single_routes : Routes (.isolated (Fin n)) single := by
  intro i j
  simp [single, Flow.isolated, eq_comm]

def destinations (g : Flow (Fin n)) : Fin n → List (Fin n) :=
  let table := Vector.ofFn fun i => (List.finRange n).filter (g.reach i)
  fun i => table[i.val]

theorem destinations_routes (g : Flow (Fin n)) : Routes g (destinations g) := by
  intro i j
  simp [destinations, List.mem_finRange]

variable {d : Nat} {K : Type} [DecidableEq K]
local notation "C" => Comp (model d K)
local notation "B" => Bound (Fin n) C

def divide (route : Fin n → List (Fin n)) (ps : List (Circuit B)) :=
  let xs := vector ps
  Grouping.group xs (labels route xs)

/-- A single factor cannot split. In particular, a long disjunction
alone needs no lower-by-upper scan, even if every atom shares one slot. -/
def parts (route : Fin n → List (Fin n)) (p : Circuit B) : List (Circuit B) :=
  match p with
  | .both .. => divide route (factors p)
  | _ => [p]

private theorem singleton (route : Fin n → List (Fin n)) (p : Circuit B) :
    divide route [p] = [p] := by
  have eq : labels route (vector [p]) = id := by
    funext i
    exact Subsingleton.elim (α := Fin 1) _ _
  rw [divide, eq, Grouping.group_id]
  simp [vector]

theorem parts_eq (route : Fin n → List (Fin n)) (p : Circuit B) :
    parts route p = divide route (factors p) := by
  cases p with
  | both => rfl
  | _ => exact (singleton _ _).symm

variable {g : Flow (Fin n)} {route : Fin n → List (Fin n)}

theorem divide_iff (r : Routes g route) (ps : List (Circuit B)) :
    (∀ p ∈ divide route ps, Circuit.Feasible g p) ↔
      ∃ v, g.Respects v ∧ ∀ p ∈ ps, p.Holds (Bound.Holds v) := by
  rw [divide, Grouping.group_iff g _ _ (safe r _)]
  exact exists_congr fun v => and_congr_right fun _ => forall_vector _ _

theorem parts_iff (r : Routes g route) (p : Circuit B) :
    (∀ q ∈ parts route p, Circuit.Feasible g q) ↔ Circuit.Feasible g p := by
  rw [parts_eq, divide_iff r, Circuit.Feasible]
  exact exists_congr fun v => and_congr_right fun _ => factors_iff _ _

theorem parts_apart (r : Routes g route) (p : Circuit B) :
    (parts route p).Pairwise (Circuit.Apart g) := by
  rw [parts_eq]
  exact Grouping.group_apart _ _ _ (safe r _)

theorem parts_cost (route : Fin n → List (Fin n)) (p : Circuit B)
    (cost : Circuit B → Nat) (add : ∀ a b, cost (.both a b) = cost a + cost b) :
    ((parts route p).map cost).sum = cost p := by
  rw [parts_eq, divide, Grouping.group_cost _ _ cost add]
  simp only [vector, Vector.toList_mk]
  induction p with
  | both p q hp hq => rw [factors_both, List.map_append, List.sum_append, add, hp, hq]
  | _ => simp [factors, flatten]

/-- Pairwise independent factors retain their input order and multiplicity. -/
theorem divide_id (r : Routes g route) (ps : List (Circuit B))
    (ok : ps.Pairwise (Circuit.Apart g)) : divide route ps = ps := by
  have sep : Safe g (vector ps) id := by
    intro i j ne
    simp only [vector, Vector.getElem_mk, List.getElem_toArray]
    have diff : i.val ≠ j.val := fun h => ne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne diff with lt | gt
    · exact List.pairwise_iff_getElem.mp ok _ _ _ _ lt
    · exact (List.pairwise_iff_getElem.mp ok _ _ _ _ gt).symm
  rw [divide, labels_id r sep, Grouping.group_id]
  simp [vector]

end Yulang.Demand.Components
