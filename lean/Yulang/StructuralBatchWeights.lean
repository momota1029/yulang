import Yulang.StructuralBatchFront
import Yulang.StructuralBatchShape

/-!
# Accounting for structural nodes in batches

A homogeneous batch spends one outer node per entry when exposing its
components. Flattening a binary head creates one more list entry and
removes one structural node. Dropping bottom or top removes both.
-/

namespace Yulang.StructuralDecisions.Batch

open SignedStructural
variable {d : Nat} {K : Type u}
local notation "T" => Ty d K
local notation "R" => Directed.Row d K

theorem base_weight (b : Inference.Base) (n : Nat) :
    weight (Shape.base b n : Shape d K).unpack = n := by
  rw [Shape.unpack]
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, weight_cons, nodes, ih, Nat.add_comm]

theorem pair_weight (ps : List (T × T)) :
    weight (Shape.pair ps).unpack =
      ps.length + weight (ps.map Prod.fst) + weight (ps.map Prod.snd) := by
  rw [Shape.unpack]
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.length_cons, weight_cons, nodes]
    omega

theorem tag_weight (i : Nat) (ts : List T) :
    weight (Shape.tag i ts).unpack = ts.length + weight ts := by
  rw [Shape.unpack]
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.length_cons, weight_cons, nodes]
    omega

theorem arrow_weight (ps : List (T × R × T × R)) :
    weight (Shape.arrow ps).unpack =
      ps.length + weight (ps.map Prod.fst) + weight (ps.map fun x => x.2.2.1) := by
  rw [Shape.unpack]
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.length_cons, weight_cons, nodes]
    omega

theorem length_le_weight (ts : List T) : ts.length ≤ weight ts := by
  induction ts with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
    have pos : 0 < nodes t := by cases t <;> simp only [nodes] <;> omega
    rw [List.length_cons, weight_cons]
    omega

theorem frontAcc_cost (pol : Bool) (t : T) (tail : List T) :
    (frontAcc pol t tail).length + weight (frontAcc pol t tail) ≤
      1 + nodes t + tail.length + weight tail := by
  induction t generalizing tail with
  | union a b l r | inter a b l r =>
    have := l (frontAcc pol b tail)
    have := r tail
    cases pol <;> simp [frontAcc, weight_cons, nodes] <;> omega
  | _ => cases pol <;> simp [frontAcc, weight_cons] <;> omega

theorem front_cost (pol : Bool) (xs : List T) :
    (front pol xs).length + weight (front pol xs) ≤ xs.length + weight xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    change (frontAcc pol x (front pol xs)).length +
      weight (frontAcc pol x (front pol xs)) ≤ _
    have := frontAcc_cost pol x (front pol xs)
    rw [List.length_cons, weight_cons]
    omega

end Yulang.StructuralDecisions.Batch
