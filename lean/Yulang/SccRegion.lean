import Yulang.SccLocalWork

/-! Query-local reads of a predecessor graph, as in Walk::region and
Walk::values. Push each row in slice order and pop from the end.
Charge fuel only for first visits. The initial fuel is the vertex
array's size plus one, without an up-front scan of the graph. -/
namespace Yulang.UnifiedInference.SccProjection.Region

private def run (g : Graph) : Nat → Seen → List Nat → List Nat → List Nat
  | 0, _, _, out => out.reverse
  | fuel+1, seen, todo, out =>
    match todo.dropWhile seen.contains with
    | [] => out.reverse
    | i :: rest =>
      run g fuel (seen.insert i) ((next g i).reverse ++ rest) (i :: out)

def visit (g : Graph) (s : Nat) := run g (g.size + 1) ∅ [s] []

/-- Count every pop, including repeats discarded before each fresh
vertex. This recurrence is for accounting only. -/
private def count (g : Graph) : Nat → Seen → List Nat → Nat
  | 0, _, _ => 0
  | fuel+1, seen, todo =>
    match todo.dropWhile seen.contains with
    | [] => todo.length
    | i :: rest =>
      (todo.length - rest.length) + count g fuel (seen.insert i) ((next g i).reverse ++ rest)

def pops (g : Graph) (s : Nat) := count g (g.size + 1) ∅ [s]

variable {g : Graph} {s i : Nat} {seen : Seen} {todo out : List Nat}

private structure Pending (g : Graph) (s : Nat) (seen : Seen) (todo out : List Nat) : Prop where
  index : ∀ k, k ∈ seen ↔ k ∈ out
  once : out.Nodup
  start : s ∈ seen ∨ s ∈ todo
  reached : ∀ k, k ∈ seen ∨ k ∈ todo → Path g s k
  queued : ∀ k, k ∈ seen → ∀ j ∈ next g k, j ∈ seen ∨ j ∈ todo

private theorem Pending.done (h : Pending g s seen [] out) :
    ∀ k, k ∈ out.reverse ↔ Path g s k := by
  intro k
  rw [List.mem_reverse, ← h.index]
  refine ⟨fun m => h.reached k (.inl m), ?_⟩
  intro path
  induction path with
  | start => simpa using h.start
  | step _ e ih => simpa using h.queued _ ih _ e

private theorem Pending.skip (h : Pending g s seen (i :: todo) out) (hit : i ∈ seen) :
    Pending g s seen todo out := by
  have keep (k : Nat) : (k ∈ seen ∨ k ∈ i :: todo) ↔ (k ∈ seen ∨ k ∈ todo) := by
    by_cases eq : k = i
    · simp [eq, hit]
    · simp [eq]
  exact ⟨h.index, h.once, (keep s).mp h.start, fun k m => h.reached k ((keep k).mpr m),
    fun a ha k hk => (keep k).mp (h.queued a ha k hk)⟩

private theorem Pending.trim (h : Pending g s seen todo out) :
    Pending g s seen (todo.dropWhile seen.contains) out ∧
    ∀ k rest, todo.dropWhile seen.contains = k :: rest → k ∉ seen := by
  induction todo with
  | nil => simp [h]
  | cons i tail ih =>
    simp only [List.dropWhile_cons, Std.HashSet.contains_iff_mem]
    split
    · rename_i hit
      exact ih (h.skip hit)
    · rename_i fresh
      exact ⟨h, by rintro _ _ eq; cases eq; exact fresh⟩

private theorem Pending.add (h : Pending g s seen (i :: todo) out) (fresh : i ∉ seen) :
    Pending g s (seen.insert i) ((next g i).reverse ++ todo) (i :: out) := by
  have keep (k : Nat) (m : k ∈ seen ∨ k ∈ i :: todo) :
      k ∈ seen.insert i ∨ k ∈ (next g i).reverse ++ todo := by
    simp only [Std.HashSet.mem_insert, beq_iff_eq, List.mem_append]
    rcases m with mem | mem
    · exact .inl (.inr mem)
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact .inl (.inl rfl)
      · exact .inr (.inr mem)
  refine ⟨by simp [h.index, eq_comm (a := i)], List.nodup_cons.mpr ⟨mt (h.index _).mpr fresh, h.once⟩,
    keep _ h.start, ?_, ?_⟩
  · intro k m
    simp only [Std.HashSet.mem_insert, beq_iff_eq, List.mem_append, List.mem_reverse] at m
    rcases m with (rfl | mem) | (edge | mem)
    · exact h.reached _ (.inr (.head _))
    · exact h.reached _ (.inl mem)
    · exact .step (h.reached _ (.inr (.head _))) edge
    · exact h.reached _ (.inr (.tail _ mem))
  · intro a mem k edge
    simp only [Std.HashSet.mem_insert, beq_iff_eq] at mem
    rcases mem with rfl | mem
    · exact .inr (List.mem_append.mpr (.inl (List.mem_reverse.mpr edge)))
    · exact keep k (h.queued a mem k edge)

theorem grouped_le {xs : List Nat} (once : xs.Nodup) (small : ∀ i ∈ xs, i < g.size) :
    (xs.flatMap (next g)).length ≤ Local.arcCount g := by
  let used := (List.range g.size).filter xs.contains
  have same : xs.Perm used := by
    have distinct : used.Nodup := List.nodup_range.filter _
    apply (List.perm_ext_iff_of_nodup once distinct).mpr
    intro i
    simp [used, and_iff_right_of_imp (small i)]
  rw [(same.flatMap_right (next g)).length_eq, ← Local.edge_count, Components.edges]
  suffices ∀ ys : List Nat,
      ((ys.filter xs.contains).flatMap (next g)).length ≤ (ys.flatMap (next g)).length by
    simpa [used, List.length_flatMap] using this (List.range g.size)
  intro ys
  induction ys with
  | nil => simp
  | cons x ys ih =>
    rw [List.filter_cons]
    split <;> simp only [List.flatMap_cons, List.length_append] <;> omega

private theorem run_ok (valid : Bounded g) (hs : s < g.size) (fuel : Nat)
    (h : Pending g s seen todo out) (room : g.size < fuel + out.length) :
    let xs := run g fuel seen todo out
    xs.Nodup ∧ (∀ k, k ∈ xs ↔ Path g s k) ∧
      count g fuel seen todo + (out.flatMap (next g)).length =
        todo.length + (xs.flatMap (next g)).length := by
  induction fuel generalizing seen todo out with
  | zero =>
    have small : out ⊆ List.range g.size := fun {k} m =>
      List.mem_range.mpr ((h.reached k (.inl ((h.index k).mpr m))).lt valid hs)
    have := h.once.length_le_of_subset small
    rw [List.length_range] at this
    omega
  | succ n ih =>
    have ⟨trimmed, fresh⟩ := h.trim
    have shorter := (List.dropWhile_sublist (l := todo) seen.contains).length_le
    dsimp only [run, count]
    cases eq : todo.dropWhile seen.contains with
    | nil =>
      rw [eq] at trimmed
      refine ⟨(List.reverse_perm out).nodup_iff.mpr h.once, trimmed.done, ?_⟩
      exact congrArg (todo.length + ·) ((List.reverse_perm out).flatMap_right (next g)).length_eq.symm
    | cons k rest =>
      rw [eq] at trimmed shorter
      obtain ⟨once, exactVisit, cost⟩ := ih (trimmed.add (fresh _ _ eq)) (by simp; omega)
      refine ⟨once, exactVisit, ?_⟩
      simp only [List.length_cons, List.length_append, List.length_reverse, List.flatMap_cons]
        at cost shorter ⊢
      omega

structure Correct (g : Graph) (s : Nat) : Prop where
  once : (visit g s).Nodup
  exact : ∀ i, i ∈ visit g s ↔ Path g s i
  count : pops g s = 1 + ((visit g s).flatMap (next g)).length

theorem correct (valid : Bounded g) (hs : s < g.size) : Correct g s := by
  have init : Pending g s ∅ [s] [] := by
    refine ⟨by simp, .nil, .inr (.head _), ?_, by simp⟩
    intro k mem
    rw [show k = s by simpa using mem]
    exact .start
  obtain ⟨once, result, cost⟩ := run_ok valid hs (g.size + 1) init (by simp)
  exact ⟨once, result, cost⟩

theorem pop_bound (valid : Bounded g) (hs : s < g.size) :
    pops g s ≤ 1 + Local.arcCount g := by
  have ok := correct valid hs
  rw [ok.count]
  exact Nat.add_le_add_left (grouped_le ok.once
    (fun i m => ((ok.exact i).mp m).lt valid hs)) _

end Yulang.UnifiedInference.SccProjection.Region
