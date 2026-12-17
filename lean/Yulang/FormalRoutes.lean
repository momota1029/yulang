import Yulang.SchemeRow

/-!
Graph::callback_sources. Each row of the forwarding table lists predecessors.
Search first stops at each other formal, then follows just the resulting
links between formals. The correspondence between names and latent row IDs
is supplied by the caller. Names are sorted on the Rust side, so we check
each list of IDs up to permutation.
-/
namespace Yulang.FormalRoutes

open BoundaryCut (Rows row)
open ReachCertificate (Reaches)
open SchemeRow (Path Edge)

/-- A nonempty forwarding path with no formal strictly inside it. -/
inductive Segment (fw : Rows) (fs : List Nat) : Nat → Nat → Prop where
  | edge {i j} : Edge fw i j → Segment fw fs i j
  | step {i j k} : Edge fw i j → j ∉ fs → Segment fw fs j k → Segment fw fs i k

variable {fw : Rows} {fs : List Nat} {i j k : Nat}

private theorem prepend (seg : Segment fw fs i j) (path : Path (Edge fw) j k) :
    Path (Edge fw) i k := by
  induction seg with
  | edge e => exact .step e path
  | step e _ _ ih => exact .step e (ih path)

/-- The summary is required only at formal destinations. -/
def Immediate (fw : Rows) (fs : List Nat) (adj : Nat → List Nat) : Prop :=
  ∀ j ∈ fs, ∀ i, i ∈ adj j ↔ i ∈ fs ∧ i ≠ j ∧ Segment fw fs i j

variable {adj : Nat → List Nat}

private theorem finish (links : Immediate fw fs adj) (hj : j ∈ fs) (hi : i ∈ fs)
    (reach : Reaches adj [k] j) (tail : i = j ∨ Segment fw fs i j) :
    Reaches adj [k] i := by
  by_cases eq : i = j
  · exact eq.symm ▸ reach
  · exact .step reach ((links j hj i).mpr ⟨hi, eq, tail.resolve_left eq⟩)

/-- Split at the first formal encountered along the path from i to k. -/
private theorem split_path (links : Immediate fw fs adj) (path : Path (Edge fw) i k)
    (hk : k ∈ fs) :
    ∃ j ∈ fs, Reaches adj [k] j ∧ (i = j ∨ Segment fw fs i j) := by
  induction path with
  | refl => exact ⟨_, hk, .seed (by simp), .inl rfl⟩
  | @step i u k edge _ ih =>
    obtain ⟨j, hj, reach, tail⟩ := ih hk
    by_cases hu : u ∈ fs
    · exact ⟨u, hu, finish links hj hu reach tail, .inr (.edge edge)⟩
    · have ne : u ≠ j := fun eq => hu (eq.symm ▸ hj)
      exact ⟨j, hj, reach, .inr (.step edge hu (tail.resolve_left ne))⟩

/-- Following only immediate links recovers all reachable formal origins. -/
theorem closure_iff (links : Immediate fw fs adj) (hk : k ∈ fs) (i : Nat) :
    Reaches adj [k] i ↔ i ∈ fs ∧ Path (Edge fw) i k := by
  constructor
  · intro reach
    induction reach with
    | seed mem =>
      rw [List.mem_singleton.mp mem]
      exact ⟨hk, .refl _⟩
    | step _ edge ih =>
      obtain ⟨hi, _, seg⟩ := (links _ ih.1 _).mp edge
      exact ⟨hi, prepend seg ih.2⟩
  · rintro ⟨hi, path⟩
    obtain ⟨j, hj, reach, tail⟩ := split_path links path hk
    exact finish links hj hi reach tail

private def stop (fw : Rows) (fs : List Nat) (k j : Nat) : List Nat :=
  if j ≠ k ∧ j ∈ fs then [] else row fw j

/-- The walk may revisit its root. In that case discard the cycle,
so even the root never occurs in the interior of the witness. -/
private theorem stop_iff :
    Reaches (stop fw fs k) [k] i ↔ i = k ∨ Segment fw fs i k := by
  constructor
  · intro reach
    induction reach with
    | seed mem => exact .inl (List.mem_singleton.mp mem)
    | @step j i _ e ih =>
      unfold stop at e
      split at e
      · contradiction
      · next h =>
        by_cases eq : j = k
        · subst j
          exact .inr (.edge e)
        · exact .inr (.step e (fun hj => h ⟨eq, hj⟩) (ih.resolve_left eq))
  · rintro (rfl | seg)
    · exact .seed (by simp)
    · induction seg with
      | @edge i j e => exact .step (i := j) (.seed (by simp)) (by simpa [stop, Edge] using e)
      | step e outside _ ih => exact .step ih (by simpa [stop, outside, Edge] using e)

abbrev Route := Nat × List Nat × List Nat

/-- Parameter port IDs count with multiplicity. Formal latent rows are the
distinct keys of the function table after the initial guards pass. -/
def enabled (params computations fs : List Nat) (fw : Rows) : Bool :=
  params.length >= 3 && !fw.isEmpty && params.any computations.contains && fs.length >= 2

-- A skipped search has the singleton closure. The checker still verifies it.
private def order (visits : Rows) (k : Nat) := (visits.lookup k).getD [k]

private def direct (fs : List Nat) (first : Rows) (k : Nat) :=
  (order first k).filter fun i => fs.contains i && i != k

private def sources (second : Rows) (k : Nat) :=
  (order second k).filter fun i => i != k

private def targets (fs : List Nat) (first : Rows) :=
  fs.filter fun k => !(direct fs first k).isEmpty

/-- First and second supply the first-visit order (root included) for each
search Rust runs. Missing and extra search keys are rejected. -/
def check (params computations fs : List Nat) (fw first second : Rows)
    (routes : List Route) : Bool :=
  if enabled params computations fs fw then
    decide fs.Nodup &&
    decide ((first.map Prod.fst).Perm (fs.filter (fw.map Prod.fst).contains)) &&
    decide ((second.map Prod.fst).Perm (targets fs first)) &&
    decide ((routes.map Prod.fst).Perm (targets fs first)) &&
    (fs.all fun k =>
      ReachCertificate.check (stop fw fs k) [k] (order first k) &&
      ReachCertificate.check (direct fs first) [k] (order second k)) &&
    routes.all fun r =>
      decide (r.2.1.Perm (direct fs first r.1)) &&
      decide (r.2.2.Perm (sources second r.1))
  else first.isEmpty && second.isEmpty && routes.isEmpty

variable {params computations : List Nat} {first second : Rows} {routes : List Route}

theorem skipped (h : check params computations fs fw first second routes = true)
    (off : enabled params computations fs fw = false) :
    first = [] ∧ second = [] ∧ routes = [] := by
  simpa [check, off, and_assoc] using h

private theorem mem_direct :
    i ∈ direct fs first k ↔ i ∈ order first k ∧ i ∈ fs ∧ i ≠ k := by
  simp [direct]

private theorem mem_target :
    k ∈ targets fs first ↔ k ∈ fs ∧ direct fs first k ≠ [] := by
  simp [targets]

private theorem first_exact
    (valid : ∀ k ∈ fs, ReachCertificate.check (stop fw fs k) [k] (order first k) = true) :
    Immediate fw fs (direct fs first) := by
  intro k hk i
  rw [mem_direct, ReachCertificate.exact_of_check (valid k hk), stop_iff]
  exact ⟨fun ⟨seg, hi, ne⟩ => ⟨hi, ne, seg.resolve_left ne⟩,
    fun ⟨hi, ne, seg⟩ => ⟨.inr seg, hi, ne⟩⟩

private theorem nonempty (reach : Reaches adj [k] i) (ne : i ≠ k) : adj k ≠ [] := by
  induction reach with
  | seed mem => exact absurd (List.mem_singleton.mp mem) ne
  | @step j i _ e ih =>
    by_cases eq : j = k
    · subst j
      intro empty
      rw [empty] at e
      contradiction
    · exact ih eq

/-- All route rows have unique keys, exactly the active search destinations.
Their direct and transitive lists are duplicate free and exact. -/
theorem routes_of_check (h : check params computations fs fw first second routes = true)
    (on : enabled params computations fs fw = true) :
    (routes.map Prod.fst).Nodup ∧
    (∀ k, k ∈ routes.map Prod.fst ↔ k ∈ fs ∧
      ∃ i ∈ fs, i ≠ k ∧ Segment fw fs i k) ∧
    (∀ k d s, (k, d, s) ∈ routes →
      d.Nodup ∧ s.Nodup ∧
      (∀ i, i ∈ d ↔ i ∈ fs ∧ i ≠ k ∧ Segment fw fs i k) ∧
      (∀ i, i ∈ s ↔ i ∈ fs ∧ i ≠ k ∧ Path (Edge fw) i k)) := by
  simp only [check, on, ite_true, Bool.and_eq_true_iff, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨nd, _⟩, _⟩, keys⟩, orders⟩, rows⟩ := h
  have links : Immediate fw fs (direct fs first) :=
    first_exact fun k hk => (orders k hk).1
  refine ⟨keys.symm.nodup (List.Pairwise.filter _ nd), ?_, ?_⟩
  · intro k
    rw [keys.mem_iff, mem_target]
    constructor
    · rintro ⟨hk, occurs⟩
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ occurs
      exact ⟨hk, i, (links _ hk i).mp hi⟩
    · rintro ⟨hk, i, hi⟩
      have mem := (links _ hk i).mpr hi
      exact ⟨hk, fun empty => List.not_mem_nil (empty ▸ mem)⟩
  · intro k d s mem
    have hk := (mem_target.mp (keys.mem_iff.mp (List.mem_map_of_mem mem))).1
    obtain ⟨h₁, h₂⟩ := orders k hk
    obtain ⟨pd, ps⟩ := rows (k, d, s) mem
    refine ⟨pd.symm.nodup (List.Pairwise.filter _ (ReachCertificate.nodup_of_check h₁)),
      ps.symm.nodup (List.Pairwise.filter _ (ReachCertificate.nodup_of_check h₂)),
      fun i => pd.mem_iff.trans (links k hk i), ?_⟩
    intro i
    refine ps.mem_iff.trans ?_
    change i ∈ sources second k ↔ _
    simp only [sources, List.mem_filter, bne_iff_ne, ReachCertificate.exact_of_check h₂,
      closure_iff links hk]
    exact ⟨fun ⟨⟨hi, path⟩, ne⟩ => ⟨hi, ne, path⟩, fun ⟨hi, ne, path⟩ => ⟨⟨hi, path⟩, ne⟩⟩

/-- Pairwise characterization including missing route rows and all early
returns. The original forwarding relation alone determines sources. -/
theorem exact_of_check (h : check params computations fs fw first second routes = true)
    (i k : Nat) :
    ((∃ d s, (k, d, s) ∈ routes ∧ i ∈ d) ↔
      enabled params computations fs fw = true ∧ k ∈ fs ∧ i ∈ fs ∧ i ≠ k ∧ Segment fw fs i k) ∧
    ((∃ d s, (k, d, s) ∈ routes ∧ i ∈ s) ↔
      enabled params computations fs fw = true ∧ k ∈ fs ∧ i ∈ fs ∧ i ≠ k ∧ Path (Edge fw) i k) := by
  cases on : enabled params computations fs fw with
  | false => simp [(skipped h on).2.2]
  | true =>
    obtain ⟨_, keys, rows⟩ := routes_of_check h on
    have formal : ∀ d s, (k, d, s) ∈ routes → k ∈ fs :=
      fun _ _ mem => ((keys k).mp (List.mem_map_of_mem mem)).1
    have find : k ∈ routes.map Prod.fst → ∃ d s, (k, d, s) ∈ routes := by
      intro mem
      obtain ⟨⟨_, d, s⟩, member, rfl⟩ := List.mem_map.mp mem
      exact ⟨d, s, member⟩
    constructor
    · constructor
      · rintro ⟨d, s, mem, hi⟩
        exact ⟨rfl, formal d s mem, ((rows k d s mem).2.2.1 i).mp hi⟩
      · rintro ⟨_, hk, spec⟩
        obtain ⟨d, s, mem⟩ := find ((keys k).mpr ⟨hk, i, spec⟩)
        exact ⟨d, s, mem, ((rows k d s mem).2.2.1 i).mpr spec⟩
    · constructor
      · rintro ⟨d, s, mem, hi⟩
        exact ⟨rfl, formal d s mem, ((rows k d s mem).2.2.2 i).mp hi⟩
      · rintro ⟨_, hk, hi, ne, path⟩
        simp only [check, on, ite_true, Bool.and_eq_true_iff, decide_eq_true_eq,
          List.all_eq_true] at h
        have links : Immediate fw fs (direct fs first) :=
          first_exact fun j hj => (h.1.2 j hj).1
        have reach := (closure_iff links hk i).mpr ⟨hi, path⟩
        have dest := mem_target.mpr ⟨hk, nonempty reach ne⟩
        obtain ⟨d, s, mem⟩ := find (h.1.1.2.mem_iff.mpr dest)
        exact ⟨d, s, mem, ((rows k d s mem).2.2.2 i).mpr ⟨hi, ne, path⟩⟩

end Yulang.FormalRoutes
