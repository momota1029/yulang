import Yulang.RustPartition

/-! The call graph in recursive/branch/infer.rs can be scheduled directly
when every call is to the same or a later declaration. The exact order
matters for the first diagnostic, even for unrelated declarations. -/
namespace Yulang.UnifiedInference.SccProjection.OrderedCalls

open Kosaraju

/-- Includes self calls and repeated targets, including erased calls. -/
def Forward (g : Graph) := ∀ ⦃i j⦄, j ∈ next g i → i ≤ j

variable {g : Graph} {i j : Nat}

theorem path_le (f : Forward g) (p : Path g i j) : i ≤ j := by
  induction p with
  | start => exact Nat.le_refl _
  | step _ edge ih => exact Nat.le_trans ih (f edge)

theorem mutual_iff (f : Forward g) : Mutual g i j ↔ i = j :=
  ⟨fun h => Nat.le_antisymm (path_le f h.1) (path_le f h.2),
    fun h => h ▸ Mutual.refl g i⟩

private theorem skip (g : Graph) (s : Seen) (xs : List Nat)
    (old : ∀ x ∈ xs, x ∈ s) (fuel : Nat) (rest : List Task) (out : List Nat) :
    walk g (fuel + xs.length) s (xs.map .enter ++ rest) out = walk g fuel s rest out := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, Nat.add_succ, List.map_cons, List.cons_append,
      walk, old x (.head _), ↓reduceIte]
    exact ih (fun y hy => old y (.tail _ hy))

private theorem roots (g : Graph) (back : ∀ ⦃i j⦄, j ∈ next g i → j ≤ i)
    (n m : Nat) (s : Seen) (out : List Nat) (seen : ∀ j, j ∈ s ↔ j < m) :
    let xs := List.range' m n
    walk g (n + credit g ∅ xs) s (xs.map .enter) out = xs.reverse ++ out := by
  induction n generalizing m s out with
  | zero => simp [walk, credit]
  | succ n ih =>
    let xs := List.range' (m+1) n
    have cost : n + 1 + credit g ∅ (m :: xs) =
        n + credit g ∅ xs + 1 + (next g m).length + 1 := by
      simp only [credit, List.map_cons, List.sum_cons, Std.HashSet.not_mem_empty, ↓reduceIte]
      omega
    have more (j) : j ∈ s.insert m ↔ j < m+1 := by
      rw [Std.HashSet.mem_insert, beq_iff_eq, seen]
      omega
    change walk g (n + 1 + credit g ∅ (m :: xs)) s ((m :: xs).map .enter) out =
      (m :: xs).reverse ++ out
    rw [cost, List.map_cons, walk, ite_eq_right (by simp [seen]),
      skip _ _ _ (fun j h => (more j).mpr (Nat.lt_succ_of_le (back h))),
      walk, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih _ _ _ more

theorem finish_eq (ok : Bounded g) (f : Forward g) :
    finish (reverse g) = (List.range g.size).reverse := by
  have back : ∀ ⦃i j⦄, j ∈ next (reverse g) i → j ≤ i :=
    fun _ _ e => f ((reverse_edge ok).mp e)
  simp only [finish, budget, reverse_size, List.range_eq_range']
  simpa only [List.append_nil] using roots _ back g.size 0 ∅ [] (by simp)

private theorem push_seen (q : Queue) (xs : List Nat) (old : ∀ x ∈ xs, x ∈ q.seen) :
    xs.foldl push q = q := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.foldl_cons, push, ite_eq_left (old i (.head _))]
    exact ih (fun j hj => old j (.tail _ hj))

private theorem gather_one {s : Seen} (hi : i < g.size)
    (old : ∀ j ∈ next g i, j ∈ s.insert i) :
    gather g s i = (s.insert i, ⟨i, [i]⟩) := by
  unfold gather
  obtain ⟨n, eq⟩ := Nat.exists_eq_succ_of_ne_zero (show g.size ≠ 0 by omega)
  rw [eq, collect]
  simp only [push_seen ⟨s.insert i, []⟩ _ old]
  cases n <;> rfl

private theorem groups (ok : Bounded g) (f : Forward g) (n : Nat) (hn : n ≤ g.size)
    (s : Seen) (seen : ∀ j, j < g.size → (j ∈ s ↔ n ≤ j)) (acc : List Sweep.Group) :
    drive g (List.range n).reverse s acc =
      acc.reverse ++ (List.range n).reverse.map (fun i => ⟨i, [i]⟩) := by
  induction n generalizing s acc with
  | zero => simp [drive]
  | succ n ih =>
    have fresh : n ∉ s := by simp [seen n hn]
    have more (j) (hj : j < g.size) : j ∈ s.insert n ↔ n ≤ j := by
      rw [Std.HashSet.mem_insert, beq_iff_eq, seen j hj]
      omega
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      drive, ite_eq_right fresh, gather_one hn (fun j h => (more j (ok h)).mpr (f h))]
    simpa using ih (by omega) _ more (⟨n,[n]⟩ :: acc)

/-- The exact member order and same-component test used by the solver.
No assumptions on the order of targets within a row or on duplication. -/
theorem schedule_eq {work : Nat} {o : Partition.Output} (ok : Bounded g) (f : Forward g)
    (run : Partition.Run g [] work o) :
    o.groups.members.toList = (List.range g.size).reverse.map (fun i => [i]) ∧
    ∀ i j, i < g.size → j < g.size → (o.slot i = o.slot j ↔ i = j) := by
  constructor
  · rw [(Partition.numbered ok run).1, RustCollect.members ok, partition, finish_eq ok f,
      groups ok f _ (Nat.le_refl _) _ (by simp)]
    simp [Function.comp_def]
  · intro i j hi hj
    exact ((Partition.guarantee ok (by simp) run).1.components _ _ hi hj).trans (mutual_iff f)

end Yulang.UnifiedInference.SccProjection.OrderedCalls
