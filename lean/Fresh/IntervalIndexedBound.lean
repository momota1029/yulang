import Fresh.IntervalIndexedStep

namespace Fresh.Interval.Indexed
open Refine

-- Constructive cardinality bound, also when the cover has duplicates.
private theorem count {α} [DecidableEq α] {xs ys : List α} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have lt : (ys.filter (fun y => decide (y ≠ x))).length < ys.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨x,sub (.head _),by simp⟩
    apply Nat.lt_of_le_of_lt (ih tail _) lt
    intro y h
    exact List.mem_filter.mpr ⟨sub (.tail _ h),decide_eq_true (fun eq => fresh (eq ▸ h))⟩

variable {cs : Constraints} {g : Graph} {s : Stack}

theorem Inv.rowLength (v : Inv cs g s) {x} (m : x ∈ nodes cs) :
    (g.upper x).length + 1 ≤ (nodes cs).length := by
  have nd : (x::g.upper x).Nodup :=
    List.nodup_cons.mpr ⟨fun h => v.strict _ ((v.rows.hi _ _).mp h) rfl,v.rows.unique _⟩
  exact count nd (List.cons_subset.mpr ⟨m,fun _ h => (v.done ((v.rows.hi _ _).mp h)).valid.2⟩)

theorem Inv.cap (v : Inv cs g s) :
    g.done.length ≤ (nodes cs).length * ((nodes cs).length - 1) := by
  let rowEdges := fun x => (g.upper x).map (x,·)
  have sub : g.done ⊆ (nodes cs).flatMap rowEdges := by
    rintro ⟨x,y⟩ m
    exact List.mem_flatMap.mpr ⟨x,(v.done m).valid.1,
      List.mem_map.mpr ⟨y,(v.rows.hi _ _).mpr m,rfl⟩⟩
  refine Nat.le_trans (count v.rows.nodup sub) ?_
  suffices bound : ∀ ns ⊆ nodes cs,
      (ns.flatMap rowEdges).length ≤ ns.length * ((nodes cs).length - 1) from
    bound _ (List.Subset.refl _)
  intro ns incl
  induction ns with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hit,tail⟩ := List.cons_subset.mp incl
    simp only [List.flatMap_cons,List.length_append,rowEdges,List.length_map,List.length_cons,
      Nat.succ_mul]
    have one := v.rowLength hit
    have rest := ih tail
    unfold rowEdges at rest
    omega

private theorem arity (x y : I) : (children x y).length ≤ 2 := by
  cases x <;> cases y <;> simp [children]
  split <;> simp

theorem Inv.bound (v : Inv cs g s) :
    s.trials ≤ cs.length + g.done.length * ((nodes cs).length + 1) := by
  rw [v.work]
  suffices bound : ∀ es ⊆ g.done,
      volume g.upper es ≤ es.length * ((nodes cs).length + 1) from
    Nat.add_le_add_left (bound _ (List.Subset.refl _)) _
  intro es incl
  induction es with
  | nil => simp [volume]
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨hit,tail⟩ := List.cons_subset.mp incl
    rw [volume,List.length_cons,Nat.succ_mul]
    have degree := v.rowLength (v.done hit).valid.2
    have child := arity x y
    have rest := ih tail
    omega

end Fresh.Interval.Indexed
