import Yulang.RunPartition

/-!
# Reusing checked providers in the later view

Edges go from a reader to a provider. The identity of a provider and
the information observed by each reader must include any relevant
specialization, effects and evidence. The saved interface must agree
with the one a fresh check would supply at the same occurrence.

The checks below use the complete later view, even though only its new
readers are checked. The cost results count visits to definitions, with
arbitrary fixed weights. They do not account for retries or lookup costs.
-/

namespace Yulang.UnifiedInference.SharedProviders
open RunPartition

variable {α β : Type} {e : Edge α} {n l : View α}

def Shared (n l : View α) : View α := fun i => n i ∧ l i
def Fresh (n l : View α) : View α := fun i => l i ∧ ¬ n i

/-- Previously checked providers read directly by the remaining tasks. -/
def Boundary (e : Edge α) (n l : View α) : View α :=
  fun j => n j ∧ ∃ i, Fresh n l i ∧ e i j

theorem shared_closed (early : Closed e n) (late : Closed e l) :
    Closed e (Shared n l) :=
  fun _ _ h edge => ⟨early h.1 edge, late h.2 edge⟩

theorem boundary_shared (late : Closed e l) {j : α} (h : Boundary e n l j) :
    Shared n l j := by
  obtain ⟨early, _, reader, edge⟩ := h
  exact ⟨early, late reader.1 edge⟩

/-- For a later view rooted outside the early one, following the
    transferred providers' dependencies gives exactly the overlap. -/
theorem boundary_exact (early : Closed e n) {seeds : View α}
    (apart : ∀ x, seeds x → ¬ n x) (j : α) :
    Reach e (Boundary e n (Reach e seeds)) j ↔ Shared n (Reach e seeds) j := by
  refine ⟨least (shared_closed early (closed e seeds))
    (fun _ => boundary_shared (closed e seeds)), ?_⟩
  rintro ⟨inside, reached⟩
  induction reached with
  | root r => exact (apart _ r inside).elim
  | @step x y h edge ih =>
    by_cases seen : n x
    · exact .step (ih seen) edge
    · exact .root ⟨inside, x, ⟨h, seen⟩, edge⟩

theorem overlap_exact (e : Edge α) (roots : View α) (i : α) :
    Reach e (Boundary e (Now e roots) (Later e roots)) i ↔
      Shared (Now e roots) (Later e roots) i :=
  boundary_exact (closed e roots) (fun _ h => h) i

/-- A later check may consult its own view and its dependency interfaces.
    Cycles are allowed. -/
abbrev Reader (α β : Type) := View α → (α → β) → α → Prop

def Local (e : Edge α) (read : Reader α β) : Prop :=
  ∀ view i a b, (∀ j, e i j → a j = b j) → (read view a i ↔ read view b i)

def restore (early : View α) [DecidablePred early] (saved current : α → β) (i : α) : β :=
  if early i then saved i else current i

/-- Agreement on the cut is necessary and sufficient for every local
    test of the fresh readers. Internal providers need not be inspected. -/
theorem boundary_iff [DecidablePred n] (saved current : α → β) :
    (∀ j, Boundary e n l j → saved j = current j) ↔
      ∀ read : Reader α β, Local e read → ∀ i, Fresh n l i →
        (read l (restore n saved current) i ↔ read l current i) := by
  constructor
  · intro same read localRead i fresh
    apply localRead
    intro j edge
    by_cases old : n j
    · exact (ite_eq_left old).trans (same j ⟨old, i, fresh, edge⟩)
    · exact ite_eq_right old
  · rintro agree j ⟨old, i, fresh, edge⟩
    let test : Reader α β := fun _ env x => e x j → env j = current j
    have localTest : Local e test := by
      intro _ x a b eq
      exact ⟨fun ok h => (eq j h).symm.trans (ok h), fun ok h => (eq j h).trans (ok h)⟩
    have h := (agree test localTest i fresh).mpr (fun _ => rfl) edge
    simpa only [restore, ite_eq_left old] using h

def valid (env : View α → α → β) (read : Reader α β) (v : View α) : View α :=
  read v (env v)

/-- An arbitrary closed cover can share its checked providers. The saved
    and fresh interfaces need only agree across direct boundary reads. -/
theorem check_iff [DecidablePred n] {env : View α → α → β} {read : Reader α β}
    (early : Closed e n) (late : Closed e l) (cover : ∀ i, n i ∨ l i)
    (stable : Stable e (valid env read)) (localRead : Local e read)
    (same : ∀ j, Boundary e n l j → env n j = env l j) :
    Checks (valid env read) (All α) ↔
      Checks (valid env read) n ∧ ∀ i, Fresh n l i → read l (restore n (env n) (env l)) i := by
  have transfer := (boundary_iff _ _).mp same read localRead
  constructor
  · intro ok
    exact ⟨fun i h => (stable n early i h).mpr (ok i trivial),
      fun i h => (transfer i h).mpr ((stable l late i h.1).mpr (ok i trivial))⟩
  · rintro ⟨first, rest⟩ i _
    by_cases old : n i
    · exact (stable n early i old).mp (first i old)
    · have h : Fresh n l i := ⟨(cover i).resolve_left old, old⟩
      exact (stable l late i h.1).mp ((transfer i h).mp (rest i h))

theorem partition_iff (e : Edge α) (roots : View α) [DecidablePred (Now e roots)]
    {env : View α → α → β} {read : Reader α β}
    (stable : Stable e (valid env read)) (localRead : Local e read)
    (same : ∀ j, Shared (Now e roots) (Later e roots) j →
      env (Now e roots) j = env (Later e roots) j) :
    Checks (valid env read) (All α) ↔
      Checks (valid env read) (Now e roots) ∧
      ∀ i, Fresh (Now e roots) (Later e roots) i →
        read (Later e roots) (restore (Now e roots) (env (Now e roots)) (env (Later e roots))) i :=
  check_iff (closed e roots) (closed _ _) (covers e roots) stable localRead
    (fun j h => same j (boundary_shared (closed _ _) h))

/-- The transferred interfaces must describe the same input even after
    the program has run. Neither exit from execution retriggers it. -/
theorem run_iff {S D P E V : Type}
    (build : S → S × Except D P) (execute : P → S → S × Except E V)
    (check : S → S × Except D Unit) (s : S)
    (e : Edge α) (roots : View α) [DecidablePred (Now e roots)]
    {env : View α → α → β} {read : Reader α β}
    (stable : Stable e (valid env read)) (localRead : Local e read)
    (same : ∀ j, Boundary e (Now e roots) (Later e roots) j →
      env (Now e roots) j = env (Later e roots) j)
    (pre : (build s).2.isOk = true ↔ Checks (valid env read) (Now e roots))
    (post : ∀ t p, build s = (t, .ok p) →
      ((check (execute p t).1).2.isOk = true ↔
        ∀ i, Fresh (Now e roots) (Later e roots) i →
          read (Later e roots)
            (restore (Now e roots) (env (Now e roots)) (env (Later e roots))) i)) :
    Accepted (run build execute check s).2 ↔ Checks (valid env read) (All α) := by
  apply RunPartition.run_cached_iff build execute check s stable roots pre
  intro t p ready
  have transfer := (boundary_iff _ _).mp same read localRead
  refine (post t p ready).trans ⟨?_, ?_⟩
  · intro ok i outside
    have h : Fresh (Now e roots) (Later e roots) i := ⟨.root outside, outside⟩
    exact (transfer i h).mp (ok i h)
  · intro ok i h
    exact (transfer i h).mpr (ok i h.2)

variable {first rest : List α}

theorem once (a : first.Nodup) (b : rest.Nodup)
    (before : ∀ i ∈ first, n i) (after : ∀ i ∈ rest, Fresh n l i) :
    (first ++ rest).Nodup := by
  refine List.nodup_append.mpr ⟨a, b, ?_⟩
  rintro i hi _ hj rfl
  exact (after i hj).2 (before i hi)

theorem work_le (pool : List α) (all : ∀ i, i ∈ pool)
    (a : first.Nodup) (b : rest.Nodup)
    (before : ∀ i ∈ first, n i) (after : ∀ i ∈ rest, Fresh n l i) :
    first.length + rest.length ≤ pool.length := by
  rw [← List.length_append]
  exact (once a b before after).length_le_of_subset fun {i} _ => all i

/-- A complete successful run pays exactly once for each definition,
    irrespective of traversal order or how many consumers share it. -/
theorem work_exact (pool : List α) (all : ∀ i, i ∈ pool) (unique : pool.Nodup)
    (cover : ∀ i, n i ∨ l i) (a : first.Nodup) (b : rest.Nodup)
    (before : ∀ i, i ∈ first ↔ n i) (after : ∀ i, i ∈ rest ↔ Fresh n l i)
    (weight : α → Nat) :
    (first.map weight).sum + (rest.map weight).sum = (pool.map weight).sum := by
  have p : (first ++ rest).Perm pool := by
    refine (List.perm_ext_iff_of_nodup
      (once a b (fun i => (before i).mp) (fun i => (after i).mp)) unique).mpr ?_
    intro i
    refine ⟨fun _ => all i, fun _ => List.mem_append.mpr ?_⟩
    by_cases h : n i
    · exact .inl ((before i).mpr h)
    · exact .inr ((after i).mpr ⟨(cover i).resolve_left h, h⟩)
  simpa only [List.map_append, List.sum_append] using (p.map weight).sum_nat

end Yulang.UnifiedInference.SharedProviders
