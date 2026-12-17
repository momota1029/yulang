import Yulang.SccProjection

/-! Termination of the bounded traversal in SccProjection. The original
budget charges every adjacency list exactly once. Parallel edges and
already visited vertices may occupy worklist slots. -/
namespace Yulang.UnifiedInference.SccProjection

variable {g : Graph} {i j : Nat}

/-- A vertex that has not yet been expanded still owns credit for
each outgoing edge. The offset indexes a suffix of the adjacency array. -/
private def credit (seen : Seen) (offset : Nat) : List (List Nat) → Nat
  | [] => 0
  | edges :: rest =>
      (if offset ∈ seen then 0 else edges.length) + credit seen (offset + 1) rest

private theorem earlier (seen : Seen) (rows : List (List Nat)) {offset : Nat} (h : i < offset) :
    credit (seen.insert i) offset rows = credit seen offset rows := by
  induction rows generalizing offset with
  | nil => rfl
  | cons edges rest ih =>
    simp [credit, Std.HashSet.mem_insert, Nat.ne_of_lt h, ih (Nat.lt_succ_of_lt h)]

private theorem charge (seen : Seen) (rows : List (List Nat)) (offset i : Nat)
    (fresh : offset + i ∉ seen) :
    credit (seen.insert (offset+i)) offset rows + (rows[i]?.getD []).length =
      credit seen offset rows := by
  induction rows generalizing offset i with
  | nil => simp [credit]
  | cons edges rest ih =>
    cases i with
    | zero =>
      rw [Nat.add_zero] at fresh
      simp [credit, fresh, earlier seen rest (Nat.lt_succ_self offset), Nat.add_comm]
    | succ i =>
      have ne : offset + (i+1) ≠ offset := by omega
      have eq : offset + (i+1) = offset + 1 + i := by omega
      simp only [credit, Std.HashSet.mem_insert, beq_iff_eq, ne, false_or,
        List.getElem?_cons_succ, Nat.add_assoc]
      rw [eq, ih _ _ (eq ▸ fresh)]

private theorem budget (rows : List (List Nat)) (offset initial : Nat) :
    rows.foldl (fun n xs => n + xs.length) initial = initial + credit ∅ offset rows := by
  induction rows generalizing offset initial with
  | nil => simp [credit]
  | cons edges rest ih =>
    rw [List.foldl_cons, ih (offset + 1)]
    simp [credit, Nat.add_assoc]

/-- Use only the two defining equations needed from the private walker. -/
private theorem enough (g : Graph) (walk : Nat → Seen → List Nat → Option Seen)
    (empty : ∀ n seen, walk n seen [] = some seen)
    (step : ∀ n seen i rest, walk (n+1) seen (i :: rest) =
      if i ∈ seen then walk n seen rest
      else walk n (seen.insert i) (next g i ++ rest))
    (fuel : Nat) (seen : Seen) (todo : List Nat)
    (bound : todo.length + credit seen 0 g.toList ≤ fuel) :
    ∃ out, walk fuel seen todo = some out := by
  induction fuel generalizing seen todo with
  | zero =>
    cases todo with
    | nil => exact ⟨_, empty _ _⟩
    | cons => simp at bound
  | succ fuel ih =>
    cases todo with
    | nil => exact ⟨_, empty _ _⟩
    | cons i rest =>
      rw [step]
      rw [List.length_cons] at bound
      split
      · exact ih _ _ (by omega)
      · rename_i fresh
        have paid := charge seen g.toList 0 i (by simpa)
        simp only [Nat.zero_add, Array.getElem?_toList] at paid
        apply ih
        rw [List.length_append, next]
        omega

/-- The traversal cannot exhaust its budget even if the start or a
destination lies outside the array. Such a vertex has no successors. -/
theorem search_total (g : Graph) (s : Nat) : ∃ out, search g s = some out := by
  unfold search
  apply enough g
  · intro fuel seen; cases fuel <;> rfl
  · intro fuel seen i rest; rfl
  · rw [← Array.foldl_toList, budget _ 0]
    exact Nat.le_refl _

def reachable (g : Graph) (s : Nat) : Seen := (search g s).getD ∅

theorem mem_reachable : j ∈ reachable g i ↔ Path g i j := by
  obtain ⟨out, found⟩ := search_total g i
  simpa [reachable, found] using search_exact found j

theorem Path.trans {s : Nat} (first : Path g s i) (last : Path g i j) : Path g s j := by
  induction last with
  | start => exact first
  | step _ edge ih => exact .step ih edge

end Yulang.UnifiedInference.SccProjection
