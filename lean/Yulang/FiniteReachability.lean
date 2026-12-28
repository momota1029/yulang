import Yulang.Horn

/-!
# Exact reachability on a finite dependency graph

A worklist explores each reachable vertex's adjacency once. Reach is the
independent inductive path judgement. The least-model proof relates the
worklist to the original exhaustive Horn reference. The work bound counts
queue entries, excluding membership and adjacency lookup costs.
-/

namespace Yulang.FiniteReachability

abbrev Adj (n : Nat) := Fin n → List (Fin n)

inductive Reach (adj : Adj n) (seeds : List (Fin n)) : Fin n → Prop where
  | seed : vertex ∈ seeds → Reach adj seeds vertex
  | step : Reach adj seeds source → target ∈ adj source → Reach adj seeds target

def constraints (adj : Adj n) (seeds : List (Fin n)) : Horn.Problem n :=
  seeds.map Horn.Clause.seed ++
    (List.finRange n).flatMap (fun source => (adj source).map (Horn.Clause.include source))

-- Use decidable equality directly. The ordered Fin membership instance
-- in Std brings in choice through its linear order package.
local instance finMem (i : Fin n) (vs : List (Fin n)) : Decidable (i ∈ vs) :=
  decidable_of_iff (vs.any (fun j => decide (j = i)) = true) (by simp)

/-- Charge each pushed successor to an entry in its source's list.
    It provides sufficient fuel even with duplicate edges and seeds. -/
def credits (adj : Adj n) (seen vs : List (Fin n)) :=
  (vs.map fun v => if v ∈ seen then 0 else (adj v).length).sum

theorem debit (adj : Adj n) (seen : List (Fin n)) (i : Fin n) (fresh : i ∉ seen)
    (vs : List (Fin n)) :
    credits adj (i::seen) vs + (if i ∈ vs then (adj i).length else 0) ≤ credits adj seen vs := by
  induction vs with
  | nil => simp [credits]
  | cons v vs ih =>
    by_cases eq : v = i
    · subst v
      simp only [credits,List.map_cons,List.sum_cons,List.mem_cons,eq_self,true_or,
        ↓reduceIte,fresh] at *
      split at ih <;> omega
    · simp [credits,eq,Ne.symm eq] at ih ⊢
      omega

structure Scan (n : Nat) where
  seen : List (Fin n)
  pops : Nat

def Scan.bump (s : Scan n) : Scan n := ⟨s.seen,s.pops + 1⟩

def scan (adj : Adj n) : Nat → List (Fin n) → List (Fin n) → Scan n
  | 0, seen, _ => ⟨seen,0⟩
  | _+1, seen, [] => ⟨seen,0⟩
  | k+1, seen, i :: todo =>
    if i ∈ seen then (scan adj k seen todo).bump
    else (scan adj k (i :: seen) (adj i ++ todo)).bump

def budget (adj : Adj n) (seen todo : List (Fin n)) :=
  todo.length + credits adj seen (List.finRange n)

def walk (adj : Adj n) (seen todo) := scan adj (budget adj seen todo) seen todo

theorem scan_cost (adj : Adj n) (k seen todo) :
    (scan adj k seen todo).pops ≤ k := by
  induction k generalizing seen todo with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    cases todo with
    | nil => exact Nat.zero_le _
    | cons i todo =>
      rw [scan]
      split <;> exact Nat.succ_le_succ (ih ..)

theorem work (adj : Adj n) (seeds) :
    (walk adj [] seeds).pops ≤ seeds.length +
      ((List.finRange n).map fun i => (adj i).length).sum := by
  simpa [walk,budget,credits] using scan_cost adj (budget adj [] seeds) [] seeds

def closure (adj : Adj n) (seeds : List (Fin n)) : Fin n → Bool :=
  let seen := (walk adj [] seeds).seen
  fun i => decide (i ∈ seen)

theorem sound {adj : Adj n} {seeds} (k seen todo)
    (known : ∀ i ∈ seen, Reach adj seeds i)
    (queued : ∀ i ∈ todo, Reach adj seeds i) :
    ∀ i ∈ (scan adj k seen todo).seen, Reach adj seeds i := by
  induction k generalizing seen todo with
  | zero => exact known
  | succ k ih =>
    cases todo with
    | nil => exact known
    | cons i todo =>
      rw [scan]
      split
      · exact ih _ _ known (fun _ h => queued _ (.tail _ h))
      have hit := queued i (.head _)
      exact ih _ _ (List.forall_mem_cons.mpr ⟨hit,known⟩)
        (List.forall_mem_append.mpr ⟨fun _ e => .step hit e,fun _ h => queued _ (.tail _ h)⟩)

/-- On return every seen vertex has all its successors in the result. -/
theorem finish (adj : Adj n) (k seen todo) (bound : budget adj seen todo ≤ k)
    (pending : ∀ i ∈ seen, ∀ j ∈ adj i, j ∈ seen ∨ j ∈ todo) :
    let out := (scan adj k seen todo).seen
    seen ⊆ out ∧ todo ⊆ out ∧ ∀ i ∈ out, ∀ j ∈ adj i, j ∈ out := by
  induction k generalizing seen todo with
  | zero =>
    cases todo
    · exact ⟨List.Subset.refl _,List.nil_subset _,by simpa [scan] using pending⟩
    · simp [budget] at bound
  | succ k ih =>
    cases todo with
    | nil => exact ⟨List.Subset.refl _,List.nil_subset _,by simpa [scan] using pending⟩
    | cons i more =>
      rw [scan]
      simp only [budget,List.length_cons] at bound
      split
      next m =>
        have enough : budget adj seen more ≤ k := by unfold budget; omega
        obtain ⟨keep,rest,cl⟩ := ih _ _ enough (by
          intro a ha b e
          rcases pending a ha b e with h | h
          · exact .inl h
          rcases List.mem_cons.mp h with rfl | h
          · exact .inl m
          · exact .inr h)
        exact ⟨keep,List.cons_subset.mpr ⟨keep m,rest⟩,cl⟩
      next m =>
        have h := debit adj seen i m (List.finRange n)
        simp only [List.mem_finRange,↓reduceIte] at h
        have enough : budget adj (i::seen) (adj i ++ more) ≤ k := by
          simp only [budget,List.length_append]; omega
        obtain ⟨keep,rest,cl⟩ := ih _ _ enough (by
          intro a ha b e
          rcases List.mem_cons.mp ha with rfl | h
          · exact .inr (List.mem_append_left _ e)
          rcases pending a h b e with old | later
          · exact .inl (.tail _ old)
          rcases List.mem_cons.mp later with rfl | later
          · exact .inl (.head _)
          · exact .inr (List.mem_append_right _ later))
        exact ⟨fun _ h => keep (.tail _ h),List.cons_subset.mpr
          ⟨keep (.head _),fun _ h => rest (List.mem_append_right _ h)⟩,cl⟩

theorem closure_exact (adj : Adj n) (seeds : List (Fin n)) (vertex : Fin n) :
    closure adj seeds vertex = true ↔ Reach adj seeds vertex := by
  rw [closure,decide_eq_true_eq]
  constructor
  · exact sound _ [] seeds (by simp) (fun _ h => .seed h) vertex
  · obtain ⟨_,start,closed⟩ := finish adj _ [] seeds (Nat.le_refl _) (by simp)
    intro path
    induction path with
    | seed m => exact start m
    | step _ e ih => exact closed _ ih _ e

@[simp] theorem models_seed (vertex : Fin n) (value : Horn.Valuation n) :
    Horn.ModelsClause (Horn.Clause.seed vertex) value ↔ value vertex = true := by
  simp [Horn.ModelsClause, Horn.Clause.seed]

@[simp] theorem models_include (source target : Fin n) (value : Horn.Valuation n) :
    Horn.ModelsClause (Horn.Clause.include source target) value ↔
      (value source = true → value target = true) := by
  simp [Horn.ModelsClause, Horn.Clause.include]

theorem models_iff (adj : Adj n) (seeds : List (Fin n)) (value : Horn.Valuation n) :
    Horn.Models (constraints adj seeds) value ↔
      (∀ vertex ∈ seeds, value vertex = true) ∧
      (∀ source target, target ∈ adj source → value source = true → value target = true) := by
  constructor
  · intro model
    constructor
    · intro vertex present
      apply (models_seed vertex value).mp
      exact model _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨vertex, present, rfl⟩)))
    · intro source target edge
      apply (models_include source target value).mp
      apply model
      apply List.mem_append.mpr
      apply Or.inr
      apply List.mem_flatMap.mpr
      exact ⟨source, by simp, List.mem_map.mpr ⟨target, edge, rfl⟩⟩
  · rintro ⟨seeded, closed⟩ clause member
    rcases List.mem_append.mp member with initial | edge
    · obtain ⟨vertex, present, rfl⟩ := List.mem_map.mp initial
      exact (models_seed vertex value).mpr (seeded vertex present)
    · obtain ⟨source, _, member⟩ := List.mem_flatMap.mp edge
      obtain ⟨target, adjacent, rfl⟩ := List.mem_map.mp member
      exact (models_include source target value).mpr (closed source target adjacent)

theorem allModels_nonempty (adj : Adj n) (seeds : List (Fin n)) :
    Horn.allModels (constraints adj seeds) ≠ [] := by
  have allTrue : Horn.Models (constraints adj seeds) (fun _ => true) :=
    (models_iff adj seeds _).mpr ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  have present := (Horn.mem_allModels (constraints adj seeds) (fun _ => true)).mpr allTrue
  intro empty
  simp [empty] at present

theorem closure_least (adj : Adj n) (seeds : List (Fin n)) :
    Horn.IsLeastModel (constraints adj seeds) (closure adj seeds) := by
  constructor
  · apply (models_iff ..).mpr
    exact ⟨fun _ h => (closure_exact ..).mpr (.seed h),fun _ _ e h =>
      (closure_exact ..).mpr (.step ((closure_exact ..).mp h) e)⟩
  · intro value model v hit
    have h := (models_iff ..).mp model
    have path := (closure_exact ..).mp hit
    clear hit
    induction path with
    | seed m => exact h.1 _ m
    | step _ e ih => exact h.2 _ _ e ih

/-- Agreement with the exhaustive Horn reference, without enumerating
    valuations in the code used by cast lookup. -/
theorem reference (adj : Adj n) (seeds : List (Fin n)) :
    closure adj seeds = Horn.intersection (Horn.allModels (constraints adj seeds)) := by
  apply Horn.least_unique _ _ _ (closure_least adj seeds)
  constructor
  · exact Horn.intersection_models _ _ (allModels_nonempty adj seeds)
      (fun value member => (Horn.mem_allModels _ value).mp member)
  · intro value model
    exact Horn.intersection_below _ value ((Horn.mem_allModels _ value).mpr model)

theorem Reach.mono {adj other : Adj n} {seeds initial : List (Fin n)}
    (seedSubset : ∀ vertex, vertex ∈ seeds → vertex ∈ initial)
    (edgeSubset : ∀ source target, target ∈ adj source → target ∈ other source)
    {vertex : Fin n} (path : Reach adj seeds vertex) : Reach other initial vertex := by
  induction path with
  | seed member => exact .seed (seedSubset _ member)
  | step _ edge ih => exact .step ih (edgeSubset _ _ edge)

theorem Reach.append {adj : Adj n} {seeds : List (Fin n)} {middle target : Fin n}
    (first : Reach adj seeds middle) (second : Reach adj [middle] target) :
    Reach adj seeds target := by
  induction second with
  | seed member =>
      have same := List.mem_singleton.mp member
      subst same
      exact first
  | step _ edge ih => exact .step ih edge

theorem Reach.no_seed {adj : Adj n} {vertex : Fin n} : ¬ Reach adj [] vertex := by
  intro path
  induction path with
  | seed member => cases member
  | step _ _ ih => exact ih

@[simp] theorem closure_empty (adj : Adj n) (vertex : Fin n) :
    closure adj [] vertex = false := by
  cases found : closure adj [] vertex with
  | false => rfl
  | true => exact False.elim (Reach.no_seed ((closure_exact adj [] vertex).mp found))

/-- Adjacency order, seed order, and duplicate entries have no semantic effect. -/
theorem closure_congr {adj other : Adj n} {seeds initial : List (Fin n)}
    (seedEquiv : ∀ vertex, vertex ∈ seeds ↔ vertex ∈ initial)
    (edgeEquiv : ∀ source target, target ∈ adj source ↔ target ∈ other source) :
    closure adj seeds = closure other initial := by
  funext vertex
  have same : closure adj seeds vertex = true ↔ closure other initial vertex = true := by
    rw [closure_exact, closure_exact]
    exact ⟨Reach.mono (fun x => (seedEquiv x).mp) (fun x y => (edgeEquiv x y).mp),
      Reach.mono (fun x => (seedEquiv x).mpr) (fun x y => (edgeEquiv x y).mpr)⟩
  cases left : closure adj seeds vertex <;> cases right : closure other initial vertex <;>
    simp_all

/-- Reachable replacements for all starting vertices suffice to replay a path. -/
theorem Reach.from_seeds {adj : Adj n} {xs ys : List (Fin n)}
    (start : ∀ s ∈ xs, Reach adj ys s)
    {v : Fin n} (h : Reach adj xs v) : Reach adj ys v := by
  induction h with
  | seed m => exact start _ m
  | step _ e ih => exact .step ih e

/-- Every new start was visited before. The new traversal just reached a
    vertex from which every old start was reached. No cycle or acyclicity
    assumption is needed. The vertices reached in the two traversals agree. -/
theorem closure_reuse {adj : Adj n} {old fresh : List (Fin n)} {root : Fin n}
    (covers : ∀ s ∈ old, Reach adj [root] s)
    (inside : ∀ s ∈ fresh, Reach adj old s)
    (hit : Reach adj fresh root) :
    closure adj fresh = closure adj old := by
  have back : ∀ s ∈ old, Reach adj fresh s :=
    fun s mem => hit.append (covers s mem)
  funext v
  have eq : closure adj fresh v = true ↔ closure adj old v = true := by
    rw [closure_exact, closure_exact]
    exact ⟨Reach.from_seeds inside, Reach.from_seeds back⟩
  cases a : closure adj fresh v <;> cases b : closure adj old v <;> simp_all

end Yulang.FiniteReachability
