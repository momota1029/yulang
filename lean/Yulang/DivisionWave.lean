import Yulang.PendingOutputs
import Yulang.SccRegionRead

/-!
# Numeric division before a role consumes its output (§3.1, §6.3)

Division has its own result port. Its numeric implementation contributes
both the carrier and a rational floor. Until that implementation has
evidence, the result is a pending producer, even if another branch of the
consumer already supplies an integer.

These statements concern the scalar predecessor graph. A call site must
mark open parameters, structural and rigid sources, outstanding role
outputs and outstanding divisions. As in PendingOutputs, later resolution
may change the inputs of marked ports only. Cycles without a completed
producer need not admit a firing derivation.
-/
namespace Yulang.UnifiedInference.AssociatedBounds.Wave.Division

open SccProjection (Graph Path Bounded next)
open SccProjection.Region (Lower)

variable {ι : Type} {q : Query ι} {g : Graph} {i j c o : Nat} {wait : Nat → Bool}

private theorem first (path : Path g i j) :
    j = i ∨ ∃ k ∈ next g i, Path g k j := by
  induction path with
  | start => exact .inl rfl
  | step _ edge ih =>
    rcases ih with rfl | ⟨k, hk, p⟩
    · exact .inr ⟨_, edge, .start⟩
    · exact .inr ⟨k, hk, .step p edge⟩

def rooted (q : Query ι) (i : Nat) := {q with start := i}

private theorem local_seed {s : Source ι} {cap ξ : ι → Fresh.Base}
    (norm : (s.atChoice cap).Normal) :
    s.atChoice cap ≠ Lower.empty ↔ ∃ t, (s.atChoice ξ).Has t := by
  cases s with
  | fixed b =>
    change b ≠ Lower.empty ↔ ∃ t, b.Has t
    constructor
    · intro pos
      apply Classical.byContradiction
      intro h
      exact pos (Lower.equal norm Lower.normal_empty (fun t =>
        ⟨fun mem => False.elim (h ⟨t, mem⟩), fun mem => False.elim (Lower.has_empty _ mem)⟩))
    · rintro ⟨t, mem⟩ rfl
      exact Lower.has_empty _ mem
  | child k =>
    refine iff_of_true ?_ ?_
    · change atom (cap k) ≠ _
      cases cap k <;> decide
    · change ∃ t, (atom (ξ k)).Has t
      cases ξ k
      · exact ⟨.scalar 0, rfl⟩
      · exact ⟨.scalar 2, rfl⟩
      · exact ⟨.scalar 1, rfl⟩
      · exact ⟨.scalar 0, rfl⟩
      · exact ⟨.scalar 0, rfl⟩

/-- A completed dependency has heard from every predecessor. Its bit
distinguishes a numeric source from an empty graph of aliases. -/
inductive Fired (q : Query ι) (wait : Nat → Bool) : Nat → Bool → Prop
  | publish {i : Nat} (available : wait i = false)
      (normal : ((q.terms i).atChoice q.cap).Normal)
      (numeric : ((q.terms i).atChoice q.cap).join (atom .float) = atom .float)
      (flags : Nat → Bool)
      (done : ∀ j ∈ next q.graph i, Fired q wait j (flags j)) :
      Fired q wait i (decide ((q.terms i).atChoice q.cap ≠ Lower.empty) ||
        (next q.graph i).any flags)

theorem Fired.justified {positive : Bool} (f : Fired q wait i positive) :
    Ready wait (rooted q i) ∧ Capped (rooted q i) .float ∧
    ∀ ξ, Admissible q.cap ξ → (positive = true ↔ ∃ t, Denotes (rooted q i) ξ t) := by
  induction f with
  | @publish i free normal numeric flags done ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro j path
      rcases first path with rfl | ⟨k, hk, p⟩
      · exact free
      · exact (ih k hk).1 j p
    · rintro ξ ok t ⟨j, path, mem⟩
      rcases first path with eq | ⟨k, hk, p⟩
      · subst j
        have src : ((q.terms i).atChoice q.cap).Has t := by
          cases e : q.terms i with
          | fixed b => simpa [rooted, e, Source.atChoice] using mem
          | child k => exact atom_mono (ok k) t (by simpa [rooted, e, Source.atChoice] using mem)
        have h := (Lower.has_join _ (atom .float) t).mpr (.inl src)
        rwa [numeric] at h
      · exact (ih k hk).2.1 ξ ok t ⟨j, p, mem⟩
    · intro ξ ok
      rw [Bool.or_eq_true, decide_eq_true_eq, local_seed (ξ := ξ) normal, List.any_eq_true]
      constructor
      · rintro (⟨t, mem⟩ | ⟨k, hk, active⟩)
        · exact ⟨t, i, .start, mem⟩
        · obtain ⟨t,j,p,mem⟩ := ((ih k hk).2.2 ξ ok).mp active
          exact ⟨t, j, (Path.step Path.start hk).trans p, mem⟩
      · rintro ⟨t,j,p,mem⟩
        rcases first p with eq | ⟨k,hk,path⟩
        · subst j
          exact .inl ⟨t,mem⟩
        · exact .inr ⟨k, hk, ((ih k hk).2.2 ξ ok).mpr ⟨t,j,path,mem⟩⟩

/-- A local commitment for the numeric implementation adds exactly one
dependency. The result may already have other producers. -/
def publish (q : Query ι) (c o : Nat) (b : Lower) : Query ι :=
  { q with
    graph := q.graph.modify o (· ++ [c])
    terms := fun i => if o = i then .fixed (b.join (atom .rat)) else q.terms i }

variable {b : Lower}

theorem completion (pending : wait o = true) : Completion wait q (publish q c o b) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro i free
    have ne : o ≠ i := by rintro rfl; simp [free] at pending
    simp [publish, next, Array.getElem?_modify, ne]
  · intro i free
    have ne : o ≠ i := by rintro rfl; simp [free] at pending
    simp [publish, ne]

private theorem edge (inside : o < q.graph.size) :
    j ∈ next (publish q c o b).graph i ↔ j ∈ next q.graph i ∨ i = o ∧ j = c := by
  by_cases same : o = i
  · subst i
    simp [publish, next, inside, Array.getElem_modify]
  · simp [publish, next, Array.getElem?_modify, same, Ne.symm same]

private theorem previous (inside : o < q.graph.size) (p : Path q.graph i j) :
    Path (publish q c o b).graph i j := by
  induction p with
  | start => exact .start
  | step _ e ih => exact .step ih ((edge inside).mpr (.inl e))

private theorem path_iff (inside : o < q.graph.size) :
    Path (publish q c o b).graph i j ↔
      Path q.graph i j ∨ (Path q.graph i o ∧ Path q.graph c j) := by
  constructor
  · intro h
    induction h with
    | start => exact .inl .start
    | step _ e ih =>
      rw [edge inside] at e
      rcases ih with p | ⟨p, pc⟩
      · rcases e with h | ⟨rfl, rfl⟩
        · exact .inl (.step p h)
        · exact .inr ⟨p, .start⟩
      · refine .inr ⟨p, ?_⟩
        rcases e with h | ⟨rfl, rfl⟩
        · exact .step pc h
        · exact .start
  · rintro (p | ⟨p, pc⟩)
    · exact previous inside p
    · exact (Path.step (previous inside p)
        ((edge inside).mpr (.inr ⟨rfl, rfl⟩))).trans (previous inside pc)

private theorem contribution (fixed : q.terms o = .fixed b) (ξ : ι → Fresh.Base) (t : Tag) :
    (((publish q c o b).terms i).atChoice ξ).Has t ↔
      ((q.terms i).atChoice ξ).Has t ∨ i = o ∧ (atom .rat).Has t := by
  by_cases same : o = i
  · subst i
    simp [publish, fixed, Source.atChoice, Lower.has_join]
  · simp [publish, same, Ne.symm same]

/-- Full before/after equation. It includes joins with unrelated input
and holds for every shared substitution, even on a cycle. -/
theorem transfer (inside : o < q.graph.size) (fixed : q.terms o = .fixed b)
    (ξ : ι → Fresh.Base) (t : Tag) :
    Denotes (publish q c o b) ξ t ↔
      Denotes q ξ t ∨ Path q.graph q.start o ∧
        ((atom .rat).Has t ∨ Denotes (rooted q c) ξ t) := by
  constructor
  · rintro ⟨i, p, mem⟩
    rw [contribution fixed ξ t] at mem
    rw [path_iff inside] at p
    rcases p with p | ⟨po, pc⟩
    · rcases mem with m | ⟨rfl, m⟩
      · exact .inl ⟨i, p, m⟩
      · exact .inr ⟨p, .inl m⟩
    · refine .inr ⟨po, ?_⟩
      rcases mem with m | ⟨_, m⟩
      · exact .inr ⟨i, pc, m⟩
      · exact .inl m
  · rintro (⟨i,p,m⟩ | ⟨po,m | ⟨i,pc,m⟩⟩)
    · exact ⟨i, previous inside p, (contribution fixed ξ t).mpr (.inl m)⟩
    · exact ⟨o, previous inside po, (contribution fixed ξ t).mpr (.inr ⟨rfl, m⟩)⟩
    · exact ⟨i, (path_iff inside).mpr (.inr ⟨po,pc⟩), (contribution fixed ξ t).mpr (.inl m)⟩

/-- Reuse completed predecessors across successive waves. Their local
source, predecessors, and the bit already sent to every subscriber agree. -/
theorem Fired.reuse {r : Query ι} {nextWait : Nat → Bool} {positive : Bool}
    (f : Fired q wait i positive) (later : Completion wait q r)
    (monotone : ∀ j, wait j = false → nextWait j = false) :
    Fired r nextWait i positive := by
  induction f with
  | @publish k free normal numeric flags _ ih =>
    have src := later.known k free
    have deps := later.edges k free
    have byPort := Fired.publish (q := r) (monotone k free)
      (by rwa [src, later.caps]) (by rwa [src, later.caps])
      flags (by rwa [deps])
    simpa only [deps, src, later.caps] using byPort

/-- A positive firing licenses the numeric implementation. Every later
completion still has a nonempty numeric input. -/
theorem Fired.numeric {r : Query ι} (f : Fired q wait i true) (later : Completion wait q r) :
    Capped (rooted r i) .float ∧
      ∀ ξ, Admissible r.cap ξ → ∃ t, Denotes (rooted r i) ξ t := by
  have done := (f.reuse later (nextWait := wait) (fun _ h => h)).justified
  exact ⟨done.2.1, fun ξ ok => (done.2.2 ξ ok).mp rfl⟩

theorem suspended (valid : Bounded q.graph) (start : q.start < q.graph.size)
    (pending : wait o = true) (p : Path q.graph q.start o) :
    (checked q wait).1 = true := by
  cases h : (checked q wait).1 with
  | true => rfl
  | false =>
    have := (clean valid start).mp h o p
    simp [pending] at this

def release (wait : Nat → Bool) (o i : Nat) := if o = i then false else wait i

/-- A read can resume at the next wave exactly when no other pending
producer remains on its paths. A carrier is admitted only after firing. -/
theorem resumes (valid : Bounded q.graph) (start : q.start < q.graph.size)
    (inside : o < q.graph.size) (carrier : c < q.graph.size)
    (done : Fired q wait c true) :
    (checked (publish q c o b) (release wait o)).1 = false ↔ Ready (release wait o) q := by
  have sz : (publish q c o b).graph.size = q.graph.size := Array.size_modify
  have bound : Bounded (publish q c o b).graph := by
    intro i j e
    rw [sz]
    rcases (edge inside).mp e with h | ⟨_, rfl⟩
    · exact valid h
    · exact carrier
  rw [clean bound (by rw [sz]; exact start)]
  constructor
  · exact fun ready j p => ready j (previous inside p)
  · intro ready j p
    rcases (path_iff inside).mp p with old | ⟨_, fromCarrier⟩
    · exact ready j old
    · simp [release, done.justified.1 j fromCarrier]

open SccProjection (Trace)
open SccProjection.Region (Registered ids ids_mem)

/-- Register the unsolved results before projecting any consumer. SCC
compression and alias deduplication preserve every reachable result name,
including a consumer whose only input is such a result. -/
theorem projected {t : Trace} {entries : List (Nat × Nat)} {outputs : List Nat}
    (ok : t.accepts) (registered : Registered t entries) (live : outputs ⊆ t.seeds)
    (reader : Fin t.before.size) (name : Nat) :
    name ∈ ids t (outputs.map (fun j => (j, j)) ++ entries) reader ↔
      (name ∈ outputs ∧ Path t.before reader name) ∨ name ∈ ids t entries reader := by
  have full : Registered t (outputs.map (fun j => (j, j)) ++ entries) := by
    intro e m
    rcases List.mem_append.mp m with added | old
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp added
      exact live hj
    · exact registered e old
  rw [ids_mem ok full, ids_mem ok registered]
  simp [or_and_right, exists_or, and_assoc]

end Yulang.UnifiedInference.AssociatedBounds.Wave.Division
