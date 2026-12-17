import Yulang.SccLocalWork

/-! Query-local reads of a predecessor graph, as in Walk::region and
Walk::values. Push each row in slice order and pop from the end.
Charge fuel only for first visits. Roots are supplied in push order.
The initial fuel is the vertex array's size plus one, without an
up-front scan of the graph. -/
namespace Yulang.UnifiedInference.SccProjection.Region

private def run (g : Graph) : Nat → Seen → List Nat → List Nat → List Nat
  | 0, _, _, out => out.reverse
  | fuel+1, seen, todo, out =>
    match todo.dropWhile seen.contains with
    | [] => out.reverse
    | i :: rest =>
      run g fuel (seen.insert i) ((next g i).reverse ++ rest) (i :: out)

def explore (g : Graph) (roots : List Nat) := run g (g.size + 1) ∅ roots.reverse []
def visit (g : Graph) (s : Nat) := explore g [s]

/-- Count every pop, including repeats discarded before each fresh
vertex. This recurrence is for accounting only. -/
private def count (g : Graph) : Nat → Seen → List Nat → Nat
  | 0, _, _ => 0
  | fuel+1, seen, todo =>
    match todo.dropWhile seen.contains with
    | [] => todo.length
    | i :: rest =>
      (todo.length - rest.length) + count g fuel (seen.insert i) ((next g i).reverse ++ rest)

def charges (g : Graph) (roots : List Nat) := count g (g.size + 1) ∅ roots.reverse
def pops (g : Graph) (s : Nat) := charges g [s]

def Starts (g : Graph) (roots : List Nat) := ∀ i ∈ roots, i < g.size
def From (g : Graph) (roots : List Nat) (i : Nat) := ∃ s ∈ roots, Path g s i

variable {g : Graph} {s i : Nat} {roots : List Nat} {seen : Seen} {todo out : List Nat}

/-- The implementation tests the mark on every pop. Output is
recorded in order of first discovery. No counter controls this loop. -/
inductive Stack (g : Graph) : Seen → List Nat → List Nat → Nat → List Nat → Prop
  | empty {seen : Seen} {out : List Nat} : Stack g seen [] out 0 out.reverse
  | skip {seen : Seen} {out todo : List Nat} {i n : Nat} {xs : List Nat} : i ∈ seen → Stack g seen todo out n xs →
      Stack g seen (i :: todo) out (n+1) xs
  | push {seen : Seen} {out todo : List Nat} {i n : Nat} {xs : List Nat} : i ∉ seen → Stack g (seen.insert i) ((next g i).reverse ++ todo) (i :: out) n xs →
      Stack g seen (i :: todo) out (n+1) xs

theorem Stack.unique {n m : Nat} {xs ys : List Nat} (a : Stack g seen todo out n xs)
    (b : Stack g seen todo out m ys) : n = m ∧ xs = ys := by
  induction a generalizing m ys with
  | empty => cases b; exact ⟨rfl,rfl⟩
  | skip hit _ ih =>
    cases b with
    | skip _ tail => obtain ⟨rfl,rfl⟩ := ih tail; exact ⟨rfl,rfl⟩
    | push fresh _ => exact (fresh hit).elim
  | push fresh _ ih =>
    cases b with
    | push _ tail => obtain ⟨rfl,rfl⟩ := ih tail; exact ⟨rfl,rfl⟩
    | skip hit _ => exact (fresh hit).elim

private theorem resume {n : Nat} {xs : List Nat}
    (tail : Stack g seen (todo.dropWhile seen.contains) out n xs) :
    Stack g seen todo out (todo.length - (todo.dropWhile seen.contains).length + n) xs := by
  induction todo with
  | nil => simpa using tail
  | cons i rest ih =>
    by_cases hit : i ∈ seen
    · simp only [List.dropWhile_cons,Std.HashSet.contains_iff_mem,hit,↓reduceIte] at tail ⊢
      have shorter := (List.dropWhile_sublist (l := rest) seen.contains).length_le
      rw [List.length_cons, show rest.length + 1 - (rest.dropWhile seen.contains).length + n =
         rest.length - (rest.dropWhile seen.contains).length + n + 1 by omega]
      exact .skip hit (ih tail)
    · simpa [List.dropWhile_cons,hit] using tail

private structure Pending (g : Graph) (roots : List Nat) (seen : Seen) (todo out : List Nat) : Prop where
  index : ∀ k, k ∈ seen ↔ k ∈ out
  once : out.Nodup
  start : ∀ s ∈ roots, s ∈ seen ∨ s ∈ todo
  reached : ∀ k, k ∈ seen ∨ k ∈ todo → From g roots k
  queued : ∀ k, k ∈ seen → ∀ j ∈ next g k, j ∈ seen ∨ j ∈ todo

private theorem Pending.done (h : Pending g roots seen [] out) :
    ∀ k, k ∈ out.reverse ↔ From g roots k := by
  intro k
  rw [List.mem_reverse, ← h.index]
  refine ⟨fun m => h.reached k (.inl m), ?_⟩
  rintro ⟨s,hs,path⟩
  induction path with
  | start => simpa using h.start s hs
  | step _ e ih => simpa using h.queued _ ih _ e

private theorem Pending.skip (h : Pending g roots seen (i :: todo) out) (hit : i ∈ seen) :
    Pending g roots seen todo out := by
  have keep (k : Nat) : (k ∈ seen ∨ k ∈ i :: todo) ↔ (k ∈ seen ∨ k ∈ todo) := by
    by_cases eq : k = i
    · simp [eq, hit]
    · simp [eq]
  exact ⟨h.index, h.once, fun s hs => (keep s).mp (h.start s hs), fun k m => h.reached k ((keep k).mpr m),
    fun a ha k hk => (keep k).mp (h.queued a ha k hk)⟩

private theorem Pending.trim (h : Pending g roots seen todo out) :
    Pending g roots seen (todo.dropWhile seen.contains) out ∧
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

private theorem Pending.add (h : Pending g roots seen (i :: todo) out) (fresh : i ∉ seen) :
    Pending g roots (seen.insert i) ((next g i).reverse ++ todo) (i :: out) := by
  have keep (k : Nat) (m : k ∈ seen ∨ k ∈ i :: todo) :
      k ∈ seen.insert i ∨ k ∈ (next g i).reverse ++ todo := by
    simp only [Std.HashSet.mem_insert, beq_iff_eq, List.mem_append]
    rcases m with mem | mem
    · exact .inl (.inr mem)
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact .inl (.inl rfl)
      · exact .inr (.inr mem)
  refine ⟨by simp [h.index, eq_comm (a := i)], List.nodup_cons.mpr ⟨mt (h.index _).mpr fresh, h.once⟩,
    fun s hs => keep s (h.start s hs), ?_, ?_⟩
  · intro k m
    simp only [Std.HashSet.mem_insert, beq_iff_eq, List.mem_append, List.mem_reverse] at m
    rcases m with (rfl | mem) | (edge | mem)
    · exact h.reached _ (.inr (.head _))
    · exact h.reached _ (.inl mem)
    · obtain ⟨s,m,path⟩ := h.reached _ (.inr (.head _))
      exact ⟨s,m,.step path edge⟩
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

private theorem run_ok (valid : Bounded g) (hs : Starts g roots) (fuel : Nat)
    (h : Pending g roots seen todo out) (room : g.size < fuel + out.length) :
    let xs := run g fuel seen todo out
    Stack g seen todo out (count g fuel seen todo) xs ∧
    xs.Nodup ∧ (∀ k, k ∈ xs ↔ From g roots k) ∧
      count g fuel seen todo + (out.flatMap (next g)).length =
        todo.length + (xs.flatMap (next g)).length := by
  induction fuel generalizing seen todo out with
  | zero =>
    have small : out ⊆ List.range g.size := by
      intro k m
      obtain ⟨s,mem,p⟩ := h.reached k (.inl ((h.index k).mpr m))
      exact List.mem_range.mpr (p.lt valid (hs _ mem))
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
      have cut : Stack g seen (todo.dropWhile seen.contains) out 0 out.reverse := by
        rw [eq]; exact .empty
      refine ⟨by simpa [eq] using resume cut, (List.reverse_perm out).nodup_iff.mpr h.once,
        trimmed.done, ?_⟩
      exact congrArg (todo.length + ·) ((List.reverse_perm out).flatMap_right (next g)).length_eq.symm
    | cons k rest =>
      rw [eq] at trimmed shorter
      obtain ⟨stack, once, exactVisit, cost⟩ := ih (trimmed.add (fresh _ _ eq)) (by simp; omega)
      have nextStep := Stack.push (fresh _ _ eq) stack
      rw [← eq] at nextStep
      have popped := resume nextStep
      rw [eq,List.length_cons] at popped
      rw [show todo.length - (rest.length + 1) +
          (count g n (seen.insert k) ((next g k).reverse ++ rest) + 1) =
          todo.length - rest.length + count g n (seen.insert k) ((next g k).reverse ++ rest)
          by simp only [List.length_cons] at shorter; omega] at popped
      refine ⟨popped, once, exactVisit, ?_⟩
      simp only [List.length_cons, List.length_append, List.length_reverse, List.flatMap_cons]
        at cost shorter ⊢
      omega

/-- One traversal for a whole list of roots, with no up-front scan
of unused adjacency lists. Duplicate roots each cost one pop. -/
structure Coverage (g : Graph) (roots : List Nat) : Prop where
  run : Stack g ∅ roots.reverse [] (charges g roots) (explore g roots)
  once : (explore g roots).Nodup
  exact : ∀ i, i ∈ explore g roots ↔ From g roots i
  count : charges g roots = roots.length + ((explore g roots).flatMap (next g)).length

theorem coverage (valid : Bounded g) (hs : Starts g roots) : Coverage g roots := by
  have init : Pending g roots ∅ roots.reverse [] := by
    refine ⟨by simp, .nil, fun s m => .inr (List.mem_reverse.mpr m), ?_, by simp⟩
    intro k mem
    exact ⟨k, by simpa using mem, .start⟩
  obtain ⟨stack, once, result, cost⟩ := run_ok valid hs (g.size + 1) init (by simp)
  exact ⟨stack, once, result, by simpa [charges,explore] using cost⟩

theorem stack_iff (valid : Bounded g) (hs : Starts g roots) {n : Nat} {xs : List Nat} :
    Stack g ∅ roots.reverse [] n xs ↔ n = charges g roots ∧ xs = explore g roots := by
  have run := (coverage valid hs).run
  refine ⟨fun h => h.unique run, ?_⟩
  rintro ⟨rfl,rfl⟩
  exact run

theorem charges_bound (valid : Bounded g) (hs : Starts g roots) :
    charges g roots ≤ roots.length + Local.arcCount g := by
  have ok := coverage valid hs
  rw [ok.count]
  apply Nat.add_le_add_left
  apply grouped_le ok.once
  intro k m
  obtain ⟨s,h,p⟩ := (ok.exact k).mp m
  exact p.lt valid (hs _ h)

structure Correct (g : Graph) (s : Nat) : Prop where
  once : (visit g s).Nodup
  exact : ∀ i, i ∈ visit g s ↔ Path g s i
  count : pops g s = 1 + ((visit g s).flatMap (next g)).length

theorem correct (valid : Bounded g) (hs : s < g.size) : Correct g s := by
  have result := coverage valid (roots := [s]) (by simpa [Starts])
  exact ⟨result.once,by simpa [visit, From] using result.exact,result.count⟩

theorem pop_bound (valid : Bounded g) (hs : s < g.size) :
    pops g s ≤ 1 + Local.arcCount g := by
  have ok := correct valid hs
  rw [ok.count]
  exact Nat.add_le_add_left (grouped_le ok.once
    (fun i m => ((ok.exact i).mp m).lt valid hs)) _

end Yulang.UnifiedInference.SccProjection.Region
