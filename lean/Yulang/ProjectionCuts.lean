import Std

/-!
# Projecting away private tuple demands

One fixed receiver supplies one port per field. Each read checks the whole
width but observes only its chosen field. The other destinations are fresh
sinks local to this occurrence and cannot participate in outside constraints.
-/
namespace Yulang.ProjectionCuts

variable {I V : Type} {n m : Nat}

structure Request (I : Type) where
  width : Nat
  index : Nat
  result : I

variable (src : Fin n → I) (qs : Fin m → Request I)

/-- The request number, not the requested index, identifies the occurrence. -/
abbrev Edge (I : Type) (m n : Nat) := I × (I ⊕ (Fin m × Fin n))

def row (j : Fin m) : List (Edge I m n) :=
  (List.finRange n).map fun k =>
    (src k, if k.val = (qs j).index then .inl (qs j).result else .inr (j, k))

def dense : List (Edge I m n) := (List.finRange m).flatMap (row src qs)

def visible : Edge I m n → Option (I × I)
  | (a, .inl b) => some (a, b)
  | (_, .inr _) => none

/-- Compile without constructing the unselected fields, retaining every
result occurrence in request order. -/
def select : Option (List (I × I)) :=
  if h : ∀ j, (qs j).width = n ∧ (qs j).index < n then
    some ((List.finRange m).map fun j => (src ⟨(qs j).index, (h j).2⟩, (qs j).result))
  else none

theorem select_valid :
    (select src qs).isSome ↔ ∀ j, (qs j).width = n ∧ (qs j).index < n := by
  unfold select
  split <;> simp_all

private theorem row_selected (j : Fin m) (h : (qs j).index < n) :
    (row src qs j).filterMap visible = [(src ⟨(qs j).index, h⟩, (qs j).result)] := by
  let i : Fin n := ⟨(qs j).index, h⟩
  let f := fun k : Fin n => (src k, (qs j).result)
  have one : ((List.finRange n).filter (fun k => decide (k = i))).map f = [f i] := by
    rw [List.filter_eq, (List.nodup_finRange n).count, ite_eq_left (List.mem_finRange i)]
    rfl
  rw [← List.filterMap_eq_filter, List.map_filterMap] at one
  rw [row, List.filterMap_map]
  refine Eq.trans (congrArg (fun g => (List.finRange n).filterMap g) ?_) one
  funext k
  by_cases e : k.val = (qs j).index <;>
    simp [e, visible, Option.guard, i, Fin.ext_iff, f]

theorem ordered {es : List (I × I)} (hit : select src qs = some es) :
    (dense src qs).filterMap visible = es := by
  unfold select at hit
  split at hit
  · rename_i ok
    cases hit
    rw [dense, List.filterMap_flatMap]
    simp only [fun j => row_selected src qs j (ok j).2]
    simpa only [List.flatMap_map, Function.comp_def] using
      List.flatMap_singleton' ((List.finRange m).map fun j =>
        (src ⟨(qs j).index, (ok j).2⟩, (qs j).result))
  · contradiction

variable (R : V → V → Prop) (outside : (I → V) → Prop) (v : I → V)

/-- The ambient assignment includes all original ports and all read results. -/
def Full : Prop :=
  outside v ∧ (∀ j, (qs j).width = n ∧ (qs j).index < n) ∧
    ∃ privateValues : Fin m × Fin n → V,
      ∀ e ∈ dense src qs, R (v e.1) (Sum.elim v privateValues e.2)

def Cut : Prop :=
  outside v ∧ ∃ es, select src qs = some es ∧ ∀ e ∈ es, R (v e.1) (v e.2)

/-- Each unobserved sink takes its own source as witness. Reflexivity is
enough. Two reads of the same field may admit different result values. -/
theorem cut_iff (refl : ∀ a, R a a) :
    Full src qs R outside v ↔ Cut src qs R outside v := by
  constructor
  · rintro ⟨ext, valid, w, hw⟩
    obtain ⟨es, hit⟩ := Option.isSome_iff_exists.mp ((select_valid src qs).mpr valid)
    refine ⟨ext, es, hit, ?_⟩
    rw [← ordered src qs hit]
    intro e he
    obtain ⟨⟨a, b | p⟩, h, eq⟩ := List.mem_filterMap.mp he
    · cases eq
      exact hw _ h
    · contradiction
  · rintro ⟨ext, es, hit, h⟩
    have valid := (select_valid src qs).mp (by simp [hit])
    refine ⟨ext, valid, fun p => v (src p.2), ?_⟩
    intro e he
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp he
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj
    split
    · rename_i eq
      rw [ite_eq_left eq] at he
      rw [← ordered src qs hit] at h
      exact h (_, _) (List.mem_filterMap.mpr ⟨_, he, rfl⟩)
    · exact refl _

theorem counts {es : List (I × I)} (hit : select src qs = some es) :
    (dense src qs).length = m * n ∧ es.length = m ∧
    (dense src qs).length - es.length = m * (n - 1) := by
  have full : (dense src qs).length = m * n := by
    simp only [dense, List.length_flatMap, row, List.length_map, List.length_finRange,
      List.map_const', List.sum_replicate_nat]
  unfold select at hit
  split at hit
  · cases hit
    simp only [full, List.length_map, List.length_finRange, Nat.mul_sub, Nat.mul_one, and_self]
  · contradiction

/-- Merging the destinations for two reads of field zero loses this
assignment. Both selected inequalities are strict. -/
theorem distinct_results :
    Full (fun k : Fin 2 => k.val)
      (fun j : Fin 2 => ⟨2, 0, j.val + 2⟩)
      Nat.le (fun v => v 2 ≠ v 3) id := by
  apply (cut_iff _ _ _ _ _ Nat.le_refl).mpr
  refine ⟨by decide, [(0, 2), (0, 3)], by decide, ?_⟩
  simp

end Yulang.ProjectionCuts
