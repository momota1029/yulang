import Yulang.SccFinishOrder
import Yulang.SccLocalWork

/-! Stack-based depth-first search. An entry schedules the adjacency
list from left to right, followed by its return marker. Return markers
are precisely the open calls. Pushing a vertex on the output at return
therefore produces reverse finish order. -/
namespace Yulang.UnifiedInference.SccProjection.Kosaraju

private inductive Task where
  | enter (v : Nat)
  | leave (v : Nat)

private def walk (g : Graph) : Nat → Seen → List Task → List Nat → List Nat
  | _, _, [], order => order
  | 0, _, _, order => order
  | fuel+1, seen, .enter i :: rest, order =>
      if i ∈ seen then walk g fuel seen rest order else
        walk g fuel (seen.insert i) ((next g i).map .enter ++ .leave i :: rest) order
  | fuel+1, seen, .leave i :: rest, order => walk g fuel seen rest (i :: order)

/-- Each fresh entry pays for all its children and its return. -/
private def credit (g : Graph) (seen : Seen) (xs : List Nat) :=
  (xs.map fun i => if i ∈ seen then 0 else (next g i).length + 1).sum

def budget (g : Graph) := g.size + credit g ∅ (List.range g.size)

def finish (g : Graph) : List Nat :=
  walk g (budget g) ∅ ((List.range g.size).map .enter) []

variable {g : Graph} {i : Nat} {seen : Seen} {rest : List Task} {out : List Nat}

/-- A root entry and a return for each vertex, plus one entry per edge. -/
theorem budget_eq (g : Graph) : budget g = 2 * g.size + Local.arcCount g := by
  have initial (xs : List Nat) :
      credit g ∅ xs = xs.length + (xs.flatMap fun i => (next g i).map (i, ·)).length := by
    induction xs with
    | nil => simp [credit]
    | cons i xs ih =>
      rw [credit, List.map_cons, List.sum_cons, List.length_cons, List.flatMap_cons,
        List.length_append, List.length_map]
      rw [← credit, ih]
      simp only [Std.HashSet.not_mem_empty, ↓reduceIte]
      omega
  unfold budget
  rw [initial, List.length_range, ← Local.edge_count, Components.edges]
  omega

theorem reverse_budget (g : Graph) :
    budget (reverse g) ≤ 2 * g.size + Local.arcCount g := by
  have eq : Local.arcCount (reverse g) = Local.arcCount (Components.transpose g) := by
    simp [Local.arcCount, reverse, Function.comp_def]
  rw [budget_eq, reverse_size, eq]
  exact Nat.add_le_add_left (Local.transpose_le g) _

private theorem charge (g : Graph) (xs : List Nat) (fresh : i ∉ seen) :
    credit g (seen.insert i) xs + (if i ∈ xs then (next g i).length + 1 else 0) ≤
      credit g seen xs := by
  induction xs with
  | nil => simp [credit]
  | cons j xs ih =>
    simp only [credit, List.map_cons, List.sum_cons, List.mem_cons, Std.HashSet.mem_insert,
      beq_iff_eq] at ih ⊢
    by_cases same : i = j
    · subst j
      simp only [fresh, true_or, ↓reduceIte] at *
      split at ih <;> omega
    · simp only [same, false_or]
      omega

/-- Open calls in the suffix are ancestors. At a return all immediate
children must have been seen. Pending entries discharge that obligation
in the portion of the stack below them. -/
private inductive Stack (g : Graph) : (Nat → Prop) → List Task → Prop where
  | nil {s} : Stack g s []
  | enter {s i xs} (lt : i < g.size)
      (ancestors : ∀ a, .leave a ∈ xs → Path g a i)
      (tail : Stack g (fun j => s j ∨ j = i) xs) : Stack g s (.enter i :: xs)
  | leave {s i xs} (once : .leave i ∉ xs)
      (ancestors : ∀ a, .leave a ∈ xs → Path g a i)
      (children : ∀ j ∈ next g i, s j) (tail : Stack g s xs) : Stack g s (.leave i :: xs)

private theorem Stack.weaken {s s' : Nat → Prop} (ok : Stack g s rest)
    (more : ∀ j, s j → s' j) : Stack g s' rest := by
  induction ok generalizing s' with
  | nil => exact .nil
  | enter lt parents _ ih =>
    exact .enter lt parents (ih fun j h => h.imp_left (more j))
  | leave once parents children _ ih =>
    exact .leave once parents (fun j mem => more j (children j mem)) (ih more)

private theorem Stack.prepend {s : Nat → Prop} {xs : List Nat}
    (ok : Stack g (fun j => s j ∨ j ∈ xs) rest)
    (bound : ∀ i ∈ xs, i < g.size)
    (parents : ∀ i ∈ xs, ∀ a, Task.leave a ∈ rest → Path g a i) :
    Stack g s (xs.map .enter ++ rest) := by
  induction xs generalizing s with
  | nil => exact ok.weaken fun _ h => h.resolve_right (by simp)
  | cons i xs ih =>
    refine .enter (bound i (.head _)) ?_ (ih ?_ (fun j h => bound j (.tail _ h))
      (fun j h => parents j (.tail _ h)))
    · intro a mem
      exact parents i (.head _) a (by simpa using mem)
    · apply ok.weaken
      intro j h
      simpa [or_assoc] using h

private structure Inv (g : Graph) (seen : Seen) (todo : List Task) (out : List Nat) : Prop where
  stack : Stack g (· ∈ seen) todo
  visited : ∀ i, i ∈ seen ↔ i ∈ out ∨ Task.leave i ∈ todo
  cover : ∀ i, i < g.size → i ∈ seen ∨ Task.enter i ∈ todo
  apart : ∀ i, i ∈ out → Task.leave i ∉ todo
  explored : ∀ i ∈ out, ∀ j ∈ next g i, j ∈ seen
  order : Ordered g out
  distinct : out.Nodup
  bounded : ∀ i, i ∈ seen → i < g.size

private theorem Inv.skip (h : Inv g seen (.enter i :: rest) out) (hit : i ∈ seen) :
    Inv g seen rest out := by
  cases h.stack with
  | enter _ _ tail =>
    refine ⟨tail.weaken ?_, fun j => by simpa using h.visited j, ?_,
      fun j m found => h.apart j m (.tail _ found), h.explored, h.order,
      h.distinct, h.bounded⟩
    · intro k hk
      exact hk.elim id (fun eq => eq.symm ▸ hit)
    · intro j lt
      rcases h.cover j lt with old | todo
      · exact .inl old
      · cases todo with
        | head => exact .inl hit
        | tail _ later => exact .inr later

private theorem Inv.visit (h : Inv g seen (.enter i :: rest) out) (valid : Bounded g)
    (fresh : i ∉ seen) :
    Inv g (seen.insert i) ((next g i).map .enter ++ .leave i :: rest) out := by
  cases h.stack with
  | enter lt parents tail =>
    have old (j) (m : j ∈ seen) : j ∈ seen.insert i := Std.HashSet.mem_insert.mpr (.inr m)
    have unique : Task.leave i ∉ rest :=
      fun mem => fresh ((h.visited i).mpr (.inr (.tail _ mem)))
    have new : i ∈ seen.insert i := by simp
    refine ⟨?_, ?_, ?_, ?_, fun a m j e => old _ (h.explored a m j e),
      h.order, h.distinct, ?_⟩
    · apply Stack.prepend _ (fun _ edge => valid edge)
      · intro j edge a mem
        apply Path.step _ edge
        cases mem with
        | head => exact .start
        | tail _ later => exact parents a later
      · refine .leave unique parents (fun j edge => .inr edge) (tail.weaken ?_)
        intro j prior
        exact .inl (prior.elim (old j) (fun eq => eq.symm ▸ new))
    · intro j
      have eq : j ∈ seen ↔ j ∈ out ∨ Task.leave j ∈ rest := by simpa using h.visited j
      simp [Std.HashSet.mem_insert, eq, eq_comm (a := i), or_left_comm]
    · intro j hj
      rcases h.cover j hj with done | todo
      · exact .inl (old _ done)
      · cases todo with
        | head => exact .inl new
        | tail _ later => exact .inr (List.mem_append_right _ (.tail _ later))
    · intro j mem
      have ne : j ≠ i := fun eq => fresh (eq ▸ (h.visited j).mpr (.inl mem))
      have miss : Task.leave j ∉ rest := fun k => h.apart j mem (.tail _ k)
      simp [ne, miss]
    · intro j m
      rcases Std.HashSet.mem_insert.mp m with eq | old
      · exact (beq_iff_eq.mp eq) ▸ lt
      · exact h.bounded j old

private theorem Inv.leave (h : Inv g seen (.leave i :: rest) out) :
    Inv g seen rest (i :: out) := by
  cases h.stack with
  | leave once parents children tail =>
    have visited (j) : j ∈ seen ↔ j ∈ i :: out ∨ Task.leave j ∈ rest := by
      simp [h.visited, or_assoc, or_left_comm]
    have apart (j) (m : j ∈ i :: out) : Task.leave j ∉ rest := by
      cases m with
      | head => exact once
      | tail _ old => exact fun mem => h.apart j old (.tail _ mem)
    have explored (j) (m : j ∈ i :: out) : ∀ k ∈ next g j, k ∈ seen := by
      cases m with
      | head => exact children
      | tail _ old => exact h.explored _ old
    refine ⟨tail, visited, fun j lt => by simpa using h.cover j lt, apart, explored,
      .cons ?_ h.order, List.nodup_cons.mpr ⟨fun mem => h.apart _ mem (.head _), h.distinct⟩,
      h.bounded⟩
    intro j path
    induction path with
    | start => exact .inl (.head _)
    | @step x y prior edge ih =>
      rcases ih with finished | pending
      · rcases (visited y).mp (explored x finished y edge) with old | active
        · exact .inl old
        · exact .inr ⟨y, ⟨.step prior edge, parents y active⟩, fun mem => apart y mem active⟩
      · exact .inr pending

structure Finished (g : Graph) (xs : List Nat) : Prop where
  order : Ordered g xs
  distinct : xs.Nodup
  complete : ∀ i, i < g.size → i ∈ xs
  bounded : ∀ i ∈ xs, i < g.size

private theorem Inv.done (h : Inv g seen [] out) : Finished g out := by
  refine ⟨h.order, h.distinct, ?_, fun i m => h.bounded i ((h.visited i).mpr (.inl m))⟩
  intro i hi
  have mem : i ∈ seen := by simpa using h.cover i hi
  simpa using (h.visited i).mp mem

private theorem walk_ok (valid : Bounded g) (fuel : Nat) (h : Inv g seen rest out)
    (enough : rest.length + credit g seen (List.range g.size) ≤ fuel) :
    Finished g (walk g fuel seen rest out) := by
  induction fuel generalizing seen rest out with
  | zero =>
    cases rest with
    | nil => exact h.done
    | cons => simp at enough
  | succ fuel ih =>
    cases rest with
    | nil => exact h.done
    | cons task tasks =>
      rw [List.length_cons] at enough
      cases task with
      | enter i =>
        rw [walk]
        split
        · rename_i hit
          exact ih (h.skip hit) (by omega)
        · rename_i fresh
          have hi : i < g.size := by cases h.stack with | enter lt _ _ => exact lt
          have paid := charge g (List.range g.size) fresh
          rw [ite_eq_left (List.mem_range.mpr hi)] at paid
          apply ih (h.visit valid fresh)
          rw [List.length_append, List.length_map, List.length_cons]
          omega
      | leave i => exact ih h.leave (by omega)

theorem finish_ok (valid : Bounded g) : Finished g (finish g) := by
  unfold finish
  apply walk_ok valid
  · refine ⟨?_, by simp, by simp, by simp, by simp, .nil, by simp, by simp⟩
    simpa using Stack.prepend (g := g) (s := fun x => x ∈ (∅ : Seen)) (xs := List.range g.size)
      .nil (fun i h => List.mem_range.mp h) (by simp)
  · simp [budget]

end Yulang.UnifiedInference.SccProjection.Kosaraju
