import Yulang.BoundaryShape

/-!
A declaration-time snapshot of the arrow table, computation inputs and row
count. A lambda has a single stage. A scheme follows the returned arrows even
when the current domain is a computation and no entry is recorded for it.
-/
namespace Yulang.BoundaryRegistration
open BoundaryShape (Arrow)

inductive Stage (arrows : List (Nat × Arrow)) (lambda : Bool) : Nat → Nat → Prop where
  | here {i a} : arrows.lookup i = some a → Stage arrows lambda i i
  | later {i j a} : lambda = false → arrows.lookup i = some a →
      Stage arrows lambda a.2.1 j → Stage arrows lambda i j

private def trace (arrows : List (Nat × Arrow)) (lambda : Bool) : Nat → List Nat → Bool
  | root, [] => (arrows.lookup root).isNone
  | root, i :: rest =>
    root == i && match arrows.lookup root with
    | none => false
    | some a => if lambda then rest.isEmpty else trace arrows lambda a.2.1 rest

private def record (arrows : List (Nat × Arrow)) (computations : List Nat)
    (lambda : Bool) (declared i : Nat) : Option (Arrow × Bool × Nat) :=
  (arrows.lookup i).bind fun a =>
    let known := (arrows.lookup a.1).isSome
    if (!lambda && known) || !computations.contains a.1 then
      some (a, lambda || !known, declared)
    else none

def check (arrows : List (Nat × Arrow)) (computations : List Nat) (root : Nat)
    (lambda : Bool) (declared : Nat) (visited : List Nat) (actual : List (Arrow × Bool × Nat)) : Bool :=
  trace arrows lambda root visited &&
    actual == visited.filterMap (record arrows computations lambda declared)

variable {arrows : List (Nat × Arrow)} {computations visited : List Nat}
    {root declared : Nat} {lambda : Bool} {actual : List (Arrow × Bool × Nat)}

private theorem stage_iff {a : Arrow} (ha : arrows.lookup root = some a) (i : Nat) :
    Stage arrows lambda root i ↔ i = root ∨ (lambda = false ∧ Stage arrows lambda a.2.1 i) := by
  constructor
  · intro path
    cases path with
    | here => exact .inl rfl
    | later scheme hb rest =>
      cases Option.some.inj (ha.symm.trans hb)
      exact .inr ⟨scheme, rest⟩
  · rintro (rfl | ⟨scheme, rest⟩)
    · exact .here ha
    · exact .later scheme ha rest

private theorem trace_exact (h : trace arrows lambda root visited = true) (i : Nat) :
    i ∈ visited ↔ Stage arrows lambda root i := by
  induction visited generalizing root with
  | nil =>
    simp only [trace, Option.isNone_iff_eq_none] at h
    constructor
    · simp
    · intro path
      cases path <;> simp_all
  | cons j rest ih =>
    simp only [trace, Bool.and_eq_true_iff, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    cases ha : arrows.lookup root with
    | none => simp [ha] at h
    | some a =>
      rw [stage_iff ha]
      cases lambda with
      | false =>
        simp [ha] at h
        simp [ih h]
      | true =>
        simp [ha] at h
        simp [h]

def Register (arrows : List (Nat × Arrow)) (computations : List Nat) (lambda : Bool)
    (declared : Nat) (a : Arrow) (direct : Bool) (n : Nat) : Prop :=
  ((lambda = false ∧ arrows.lookup a.1 ≠ none) ∨ a.1 ∉ computations) ∧
  (direct = true ↔ lambda = true ∨ arrows.lookup a.1 = none) ∧ n = declared

private theorem record_exact (i : Nat) (a : Arrow) (direct : Bool) (n : Nat) :
    record arrows computations lambda declared i = some (a, direct, n) ↔
    arrows.lookup i = some a ∧ Register arrows computations lambda declared a direct n := by
  unfold record
  cases ha : arrows.lookup i with
  | none => simp
  | some b =>
    by_cases eq : b = a
    · subst b
      cases lambda <;> cases direct <;> cases hk : arrows.lookup a.1 <;>
        by_cases hc : a.1 ∈ computations <;> simp [Register, hk, hc, eq_comm (a := n)]
    · simp only [Option.bind_some]
      split <;> simp [eq]

theorem exact_of_check (h : check arrows computations root lambda declared visited actual = true) :
    (∀ i, i ∈ visited ↔ Stage arrows lambda root i) ∧
    (∀ a direct n, (a, direct, n) ∈ actual ↔
      (∃ i, Stage arrows lambda root i ∧ arrows.lookup i = some a) ∧
      Register arrows computations lambda declared a direct n) := by
  obtain ⟨seen, entries⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨trace_exact seen, ?_⟩
  intro a direct n
  simp only [beq_iff_eq.mp entries, List.mem_filterMap, record_exact, trace_exact seen,
    ← and_assoc, exists_and_right]

private theorem trace_unique {other : List Nat} (h : trace arrows lambda root visited = true)
    (k : trace arrows lambda root other = true) : visited = other := by
  induction visited generalizing root other with
  | nil =>
    cases other with
    | nil => rfl
    | cons j rest =>
      simp only [trace, Option.isNone_iff_eq_none] at h
      simp [trace, h] at k
  | cons i rest ih =>
    cases ha : arrows.lookup root with
    | none => simp [trace, ha] at h
    | some a =>
      cases other with
      | nil => simp [trace, ha] at k
      | cons j tail =>
        cases lambda with
        | true => simp [trace, ha] at h k; simp [← h.1, ← k.1, h.2, k.2]
        | false =>
          simp [trace, ha] at h k
          rw [← h.1, ← k.1, ih h.2 k.2]

/-- Two accepted runs agree on the full sequence, including order and multiplicity. -/
theorem unique_of_check {other : List Nat} {entries : List (Arrow × Bool × Nat)}
    (h : check arrows computations root lambda declared visited actual = true)
    (k : check arrows computations root lambda declared other entries = true) :
    visited = other ∧ actual = entries := by
  simp only [check, Bool.and_eq_true_iff, beq_iff_eq] at h k
  have eq := trace_unique h.1 k.1
  exact ⟨eq, by rw [h.2, k.2, eq]⟩

end Yulang.BoundaryRegistration
