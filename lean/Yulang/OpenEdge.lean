import Yulang.OpenPolarity
import Yulang.ValueBounds

/-!
# Sparse edges for a flat open comparison

Reuse a singleton variable as the common endpoint. This lets upper
tests in separate jobs share one query of that variable. Two singleton
ground types give a direct check. Other jobs use an auxiliary value.
Closed endpoints may still read the fixed rows, even under an arrow.
A witness for the auxiliary value is the join of all producers.
-/
namespace Yulang.OpenGraph

open Inference SignedStructural
open ValueBounds (Constraint Problem Models joinTypes joinTypes_le_iff le_joinTypes)

variable {m k d : Nat} {K : Type}
local notation "T" => TyTerm (Fin m)
local notation "R" => Directed.Row d K
local notation "V" => Fin (m + k) → Ty d K

def endpoint : T → Bool
  | .var _ => true
  | x => closed x

def Job.flat (j : Job m) : Bool := j.left.all endpoint && j.right.all endpoint

def restrict (z : V) : Fin m → Ty d K := fun i => z (Fin.castAdd k i)

private def edge (r : Fin m → R) (hub : Fin (m + k)) (left : Bool) :
    T → Constraint (m + k) R
  | .var i =>
    if left then .flow (Fin.castAdd k i) hub
    else .flow hub (Fin.castAdd k i)
  | a =>
    let t := value (assign r (fun _ => .bottom)) a
    if left then .lower t hub
    else .upper hub t

def Job.emit (r : Fin m → R) (hub : Fin k) (j : Job m) : Problem (m + k) R :=
  match j.left, j.right with
  | [], _ | _, [] => []
  | [.var i], ys => ys.map (edge r (Fin.castAdd k i) false)
  | xs, [.var i] => xs.map (edge r (Fin.castAdd k i) true)
  | [x], [y] =>
    let ρ := assign r (fun _ => .bottom)
    [.check (value ρ x) (value ρ y)]
  | xs, ys =>
    let h := Fin.natAdd m hub
    xs.map (edge r h true) ++ ys.map (edge r h false)

theorem Job.emit_length (r : Fin m → R) (hub : Fin k) (j : Job m) :
    (j.emit r hub).length ≤ j.width := by
  cases j
  simp only [emit, width]
  split <;> simp only [List.length_cons, List.length_nil, List.length_map, List.length_append] <;>
    omega

def Job.center (ρ : Fin m → Comp (model d K)) (j : Job m) : Ty d K :=
  joinTypes (j.left.map (value ρ))

private theorem edge_iff (r : Fin m → R) (hub : Fin (m + k)) (z : V) (left : Bool)
    (a : T) (ok : endpoint a = true) :
    (edge r hub left a).Holds RowLe z ↔
      if left then Subtype (value (assign r (restrict z)) a) (z hub)
      else Subtype (z hub) (value (assign r (restrict z)) a) := by
  unfold edge
  split
  · cases left <;> rfl
  · rename_i other
    have h : closed a = true := by
      unfold endpoint at ok
      split at ok
      · exact False.elim (other _ rfl)
      · exact ok
    rw [closed_value r (restrict z) (fun _ => .bottom) h]
    cases left <;> rfl

private theorem left_iff (r : Fin m → R) (z : V) (i : Fin (m + k)) (xs : List T)
    (ok : xs.all endpoint = true) :
    Models RowLe (xs.map (edge r i true)) z ↔
      ∀ a ∈ xs, Subtype (value (assign r (restrict z)) a) (z i) := by
  rw [Models, List.forall_mem_map]
  exact forall_congr' fun a => imp_congr_right fun ha =>
    edge_iff r i z true a (List.all_eq_true.mp ok a ha)

private theorem right_iff (r : Fin m → R) (z : V) (i : Fin (m + k)) (xs : List T)
    (ok : xs.all endpoint = true) :
    Models RowLe (xs.map (edge r i false)) z ↔
      ∀ a ∈ xs, Subtype (z i) (value (assign r (restrict z)) a) := by
  rw [Models, List.forall_mem_map]
  exact forall_congr' fun a => imp_congr_right fun ha =>
    edge_iff r i z false a (List.all_eq_true.mp ok a ha)

private theorem fixed (x : T) (ok : [x].all endpoint = true)
    (h : ∀ i, x = TyTerm.var i → False) : closed x = true := by
  have point := List.all_eq_true.mp ok x (by simp)
  unfold endpoint at point
  split at point
  · exact False.elim (h _ rfl)
  · exact point

private theorem emit_cases (r : Fin m → R) (hub : Fin k) (j : Job m) (z : V)
    (flat : j.flat = true) :
    (Models RowLe (j.emit r hub) z ↔ j.holds (assign r (restrict z))) ∨
    (Models RowLe (j.emit r hub) z ↔
      (∀ a ∈ j.left, Subtype (value (assign r (restrict z)) a) (z (Fin.natAdd m hub))) ∧
      (∀ b ∈ j.right, Subtype (z (Fin.natAdd m hub)) (value (assign r (restrict z)) b))) := by
  obtain ⟨xs, ys⟩ := j
  obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp flat
  simp only [Job.emit, Job.holds, Cross] at *
  split
  · left; simp [Models]
  · left; simp [Models]
  · left
    rw [right_iff r z _ _ hr, List.forall_mem_singleton]
    rfl
  · left
    rw [left_iff r z _ _ hl]
    simp only [List.forall_mem_singleton]
    rfl
  · left
    rename_i x y nx ny
    have fx := fixed x hl nx
    have fy := fixed y hr ny
    simp only [Models, List.forall_mem_singleton, Constraint.Holds]
    rw [closed_value r (restrict z) (fun _ => .bottom) fx]
    rw [closed_value r (restrict z) (fun _ => .bottom) fy]
  · right
    rw [Models, List.forall_mem_append]
    exact and_congr (left_iff r z _ _ hl) (right_iff r z _ _ hr)

theorem Job.emit_sound (r : Fin m → R) (hub : Fin k) (j : Job m) (z : V)
    (flat : j.flat = true) (sat : Models RowLe (j.emit r hub) z) :
    j.holds (assign r (restrict z)) := by
  rcases emit_cases r hub j z flat with direct | separate
  · exact direct.mp sat
  obtain ⟨hl, hr⟩ := separate.mp sat
  exact fun a ha b hb => .trans (hl a ha) (hr b hb)

theorem Job.emit_complete (r : Fin m → R) (hub : Fin k) (j : Job m) (z : V)
    (flat : j.flat = true) (sat : j.holds (assign r (restrict z)))
    (eq : z (Fin.natAdd m hub) = j.center (assign r (restrict z))) :
    Models RowLe (j.emit r hub) z := by
  rcases emit_cases r hub j z flat with direct | separate
  · exact direct.mpr sat
  rw [separate, eq, center]
  constructor
  · intro a ha
    exact le_joinTypes RowLe _ _ (List.mem_map_of_mem ha)
  · intro b hb
    apply (joinTypes_le_iff RowLe _ _).mpr
    exact List.forall_mem_map.mpr fun a ha => sat a ha b hb

end Yulang.OpenGraph
