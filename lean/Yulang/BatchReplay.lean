import Yulang.ShapeQueue

/-!
# Replaying a batch at the initial/generated boundary

A cached list keeps the first occurrence of every predecessor in order.
When new predecessors go after the initial inputs and before the children,
the same ordering results from replaying the cache. Repeated entries within
a batch or across the boundary require no disjointness assumptions.
-/
namespace Yulang.ShapeQueue

variable [mem : ∀ (x : Nat) (xs : List Nat), Decidable (x ∈ xs)]

private theorem memRemember (seen : List Nat) (x k : Nat) :
    k ∈ remember seen x ↔ k ∈ seen ∨ k = x := by
  unfold remember
  split
  · next h =>
    exact ⟨Or.inl, fun e => e.elim id (fun eq => eq.symm ▸ h)⟩
  · simp

theorem memFold (seen xs : List Nat) (k : Nat) :
    k ∈ xs.foldl remember seen ↔ k ∈ seen ∨ k ∈ xs := by
  induction xs generalizing seen with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, memRemember, List.mem_cons, or_assoc]

private theorem unchanged (seen xs : List Nat) (sub : ∀ x ∈ xs, x ∈ seen) :
    xs.foldl remember seen = seen := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨h,rest⟩ := List.forall_mem_cons.mp sub
    rw [List.foldl_cons, remember, ite_eq_left h, ih rest]

/-- Replaying a saved fold is the same as replaying its starting list
followed by its original stream, even into a different accumulator. -/
theorem foldReplay (seen seed xs : List Nat) :
    (xs.foldl remember seed).foldl remember seen =
      xs.foldl remember (seed.foldl remember seen) := by
  induction xs generalizing seed with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.foldl_cons]
    by_cases h : x ∈ seed
    · have hit := (memFold seen seed x).mpr (.inr h)
      rw [remember, ite_eq_left h, remember, ite_eq_left hit]
    · rw [remember, ite_eq_right h, List.foldl_append]
      rfl

/-- Any already observed prefix of the cache can be omitted. -/
theorem replayTail (seen seed xs : List Nat) (sub : ∀ x ∈ seed, x ∈ seen) :
    ((xs.foldl remember seed).drop seed.length).foldl remember seen =
      xs.foldl remember seen := by
  have extendsList (start : List Nat) : ∃ tail, xs.foldl remember start = start ++ tail := by
    induction xs generalizing start with
    | nil => exact ⟨[], (List.append_nil _).symm⟩
    | cons x xs ih =>
      obtain ⟨tail, eq⟩ := ih (remember start x)
      rw [List.foldl_cons, eq, remember]
      split
      · exact ⟨tail, rfl⟩
      · exact ⟨x :: tail, List.append_assoc ..⟩
  obtain ⟨tail, eq⟩ := extendsList seed
  have replay := foldReplay seen seed xs
  rw [eq, List.foldl_append, unchanged seen seed sub] at replay
  rw [eq, List.drop_left, replay]

/-- The saved list can be reused whole, including when initial is empty.
The outer accumulator need not be empty or duplicate free. -/
theorem batchReplay (seen initial added children saved : List Nat)
    (cache : saved = (initial ++ children).foldl remember []) :
    (initial ++ added ++ saved).foldl remember seen =
      (initial ++ added ++ children).foldl remember seen := by
  have sub : ∀ x ∈ initial, x ∈ (initial ++ added).foldl remember seen :=
    fun x h => (memFold ..).mpr (.inr (List.mem_append_left _ h))
  rw [cache, List.foldl_append, foldReplay, List.foldl_nil,
    List.foldl_append (l := initial) (l' := children), unchanged _ _ sub,
    List.foldl_append (l := initial ++ added)]

/-- Reuse both the already computed initial list and the suffix of the
cached result. The saved prefix length includes the initial accumulator. -/
theorem batchReplayTail (seen initial added children saved : List Nat)
    (cache : saved = (initial ++ children).foldl remember seen) :
    let base := initial.foldl remember seen
    (saved.drop base.length).foldl remember (added.foldl remember base) =
      (initial ++ added ++ children).foldl remember seen := by
  simp only [cache, List.foldl_append]
  exact replayTail _ _ _ fun x h => (memFold ..).mpr (.inl h)

/-- A destination with no initial inputs can start from the new batch and
then replay the entire cached child list. -/
theorem batchReplayEmpty (added children saved : List Nat)
    (cache : saved = children.foldl remember []) :
    saved.foldl remember (added.foldl remember []) =
      (added ++ children).foldl remember [] := by
  rw [cache, foldReplay, List.foldl_nil, List.foldl_append]

end Yulang.ShapeQueue
