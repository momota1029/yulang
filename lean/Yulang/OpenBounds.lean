import Yulang.OpenEdge

/-!
# Simultaneous projection onto the original value variables

Indices below m are shared by the entire problem. Each block gets a
distinct additional index, even if two blocks share some endpoints.
The witness extending an arbitrary assignment is used only by the proof.
-/

namespace Yulang.OpenGraph

open Inference SignedStructural
open ValueBounds (Problem Models)

variable {m k d : Nat} {K : Type}
local notation "R" => Fin m → Directed.Row d K
local notation "V" => Fin m → Ty d K
local notation "Z" => Fin (m + k) → Ty d K
local notation "B" => List (Job m)

/-- The offset runs forward. No recursive call computes a suffix length. -/
private def emitFrom (r : R) (k : Nat) (offset : Nat) (js : B)
    (room : offset + js.length ≤ k) : Problem (m + k) (Directed.Row d K) :=
  match js with
  | [] => []
  | j :: rest =>
    j.emit r (⟨offset, by simp only [List.length_cons] at room; omega⟩ : Fin k) ++
      emitFrom r k (offset + 1) rest (by simp only [List.length_cons] at room; omega)

private def collect (r : R) (k offset : Nat) (js : B)
    (room : offset + js.length ≤ k) (acc : Problem (m + k) (Directed.Row d K)) :
    Problem (m + k) (Directed.Row d K) :=
  match js with
  | [] => acc.reverse
  | j :: rest =>
    let i : Fin k := ⟨offset, by simp only [List.length_cons] at room; omega⟩
    collect r k (offset + 1) rest (by simp only [List.length_cons] at room; omega)
      ((j.emit r i).reverseAux acc)

private theorem collect_eq (r : R) (k offset : Nat) (js : B) (room : offset + js.length ≤ k)
    (acc : Problem (m + k) (Directed.Row d K)) :
    collect r k offset js room acc = acc.reverse ++ emitFrom r k offset js room := by
  induction js generalizing offset acc with
  | nil => simp [collect, emitFrom]
  | cons j rest ih =>
    rw [collect, ih, List.reverseAux_eq, List.reverse_append, List.reverse_reverse,
      List.append_assoc, emitFrom]

def edges (r : R) (js : B) : Problem (m + js.length) (Directed.Row d K) :=
  collect r js.length 0 js (by simp) []

private theorem edges_eq (r : R) (js : B) :
    edges r js = emitFrom r js.length 0 js (by simp) := by
  rw [edges, collect_eq]
  rfl

private theorem count (r : R) (k offset : Nat) (js : B) (room : offset + js.length ≤ k) :
    (emitFrom r k offset js room).length ≤ (js.map Job.width).sum := by
  induction js generalizing offset with
  | nil => exact Nat.le_refl _
  | cons j rest ih =>
    rw [emitFrom, List.length_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (Job.emit_length ..) (ih _ _)

theorem edges_length (r : R) (js : B) :
    (edges r js).length ≤ (js.map Job.width).sum := by
  rw [edges_eq]
  exact count r _ _ js _

private theorem project (r : R) (z : Z) (offset : Nat) (js : B) (room : offset + js.length ≤ k)
    (flat : ∀ j ∈ js, j.flat = true) (sat : Models RowLe (emitFrom r k offset js room) z) :
    ∀ j ∈ js, j.holds (assign r (restrict z)) := by
  induction js generalizing offset with
  | nil => simp
  | cons j rest ih =>
    rw [List.forall_mem_cons] at flat ⊢
    rw [emitFrom, Models, List.forall_mem_append] at sat
    exact ⟨j.emit_sound r _ z flat.1 sat.1, ih _ _ flat.2 sat.2⟩

private theorem liftModels (r : R) (z : Z) (offset : Nat) (js : B)
    (room : offset + js.length ≤ k) (flat : ∀ j ∈ js, j.flat = true)
    (sat : ∀ j ∈ js, j.holds (assign r (restrict z)))
    (extra : ∀ (i : Nat) (hi : i < js.length),
      z (Fin.natAdd m (⟨offset + i, by omega⟩ : Fin k)) =
        js[i].center (assign r (restrict z))) :
    Models RowLe (emitFrom r k offset js room) z := by
  induction js generalizing offset with
  | nil => simp [Models, emitFrom]
  | cons j rest ih =>
    rw [List.forall_mem_cons] at flat sat
    rw [emitFrom, Models, List.forall_mem_append]
    refine ⟨j.emit_complete r _ z flat.1 sat.1 (extra 0 (by simp)), ih _ _ flat.2 sat.2 ?_⟩
    intro i hi
    have eq := extra (i + 1) (by simpa)
    rw [List.getElem_cons_succ] at eq
    rw [← eq]
    apply congrArg z
    apply congrArg (Fin.natAdd m)
    apply Fin.ext
    simp only
    omega

theorem edges_exact (r : R) (js : B) (flat : ∀ j ∈ js, j.flat = true) (v : V) :
    (∃ z, Models RowLe (edges r js) z ∧ restrict z = v) ↔
      ∀ j ∈ js, j.holds (assign r v) := by
  rw [edges_eq]
  constructor
  · rintro ⟨z, model, rfl⟩
    exact project r z 0 js _ flat model
  · intro sat
    let ext : Fin js.length → Ty d K := fun i => js[i.val].center (assign r v)
    let z : Fin (m + js.length) → Ty d K := Fin.addCases v ext
    have back : restrict z = v := by funext i; simp only [restrict, z, Fin.addCases_left]
    refine ⟨z, liftModels r z 0 js _ flat (by rw [back]; exact sat) ?_, back⟩
    intro i hi
    rw [back]
    simp only [z, Fin.addCases_right, ext, Nat.zero_add]

end Yulang.OpenGraph
