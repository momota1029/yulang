import Yulang.AssociatedBounds

/-! §6.3. Read both endpoints in one traversal. The observation at a key
or equality site is exact only when the endpoints agree. At a covariant
site the maximum endpoint suffices. See `AssociatedBounds` for the
quantification over shared substitutions. -/
namespace Yulang.UnifiedInference.AssociatedBounds

open Fresh (Base)
open SccProjection
open SccProjection.Region (Lower visit)

structure Range where
  least : Lower
  greatest : Lower
  deriving DecidableEq, Repr

variable {ι : Type} {q : Query ι}

def Range.empty : Range := ⟨Lower.empty, Lower.empty⟩

def Range.add (q : Query ι) (r : Range) (i : Nat) : Range :=
  let s := q.terms i
  ⟨r.least.join (s.atChoice (floor ∘ q.cap)), r.greatest.join (s.atChoice q.cap)⟩

def Range.exact (r : Range) : Option Lower :=
  if r.least = r.greatest then some r.greatest else none

def scan (q : Query ι) :=
  (visit q.graph q.start).foldl (Range.add q) Range.empty

def Accumulated (q : Query ι) (xs : List Nat) (r : Range) :=
  r.least.Normal ∧ r.greatest.Normal ∧
  (∀ t, r.least.Has t ↔ ∃ i ∈ xs, ((q.terms i).atChoice (floor ∘ q.cap)).Has t) ∧
  (∀ t, r.greatest.Has t ↔ ∃ i ∈ xs, ((q.terms i).atChoice q.cap).Has t)

/-- Also valid for repeated visits. The implementation uses a worklist,
which never processes a vertex twice. -/
theorem accumulated (q : Query ι) (xs : List Nat) :
    Accumulated q xs (xs.foldl (Range.add q) Range.empty) := by
  suffices h : ∀ ys : List Nat, Accumulated q ys.reverse
      (ys.reverse.foldl (Range.add q) Range.empty) by simpa using h xs.reverse
  intro ys
  induction ys with
  | nil =>
    exact ⟨Lower.normal_empty, Lower.normal_empty, by simp [Range.empty, Lower.has_empty],
      by simp [Range.empty, Lower.has_empty]⟩
  | cons i ys ih =>
    rw [List.reverse_cons]
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨Lower.normal_join .., Lower.normal_join .., fun t => ?_, fun t => ?_⟩
    · simp only [Range.add, Lower.has_join, ih.2.2.1]
      simp [or_and_right, exists_or]
    · simp only [Range.add, Lower.has_join, ih.2.2.2]
      simp [or_and_right, exists_or]

structure Summary (q : Query ι) (r : Range) : Prop where
  normL : r.least.Normal
  normH : r.greatest.Normal
  lo : ∀ t, r.least.Has t ↔ Denotes q (floor ∘ q.cap) t
  hi : ∀ t, r.greatest.Has t ↔ Denotes q q.cap t

theorem from_visits {xs : List Nat} {r : Range}
    (full : ∀ i, i ∈ xs ↔ Path q.graph q.start i)
    (observed : xs.foldl (Range.add q) Range.empty = r) : Summary q r := by
  subst r
  obtain ⟨nL, nH, L, H⟩ := accumulated q xs
  exact ⟨nL, nH, fun t => by simpa only [full, Denotes] using L t,
    fun t => by simpa only [full, Denotes] using H t⟩

theorem summary (ok : Bounded q.graph) (inside : q.start < q.graph.size) :
    Summary q (scan q) :=
  from_visits (Region.correct ok inside).exact rfl

theorem Summary.exact {r : Range} (s : Summary q r) (b : Base) :
    r.exact = some (atom b) ↔ Fixed q b := by
  rw [universal_iff, Range.exact]
  constructor
  · intro chosen
    split at chosen
    · rename_i h
      have e := Option.some.inj chosen
      exact ⟨fun t => by rw [← s.lo, h, e], fun t => by rw [← s.hi, e]⟩
    · contradiction
  · rintro ⟨l, h⟩
    have lo := Lower.equal s.normL (normal_atom b) fun t => (s.lo t).trans (l t)
    have hi := Lower.equal s.normH (normal_atom b) fun t => (s.hi t).trans (h t)
    rw [hi, lo, ite_eq_left rfl]

theorem fixed_iff (ok : Bounded q.graph) (inside : q.start < q.graph.size) (b : Base) :
    (scan q).exact = some (atom b) ↔ Fixed q b :=
  (summary ok inside).exact b

/-- A use requiring an upper bound on the output can be verified without
requiring a unique key. -/
theorem capped_iff (ok : Bounded q.graph) (inside : q.start < q.graph.size) (b : Base) :
    (scan q).greatest.join (atom b) = atom b ↔ Capped q b := by
  have s := summary ok inside
  rw [covariant_iff]
  constructor
  · intro eq t mem
    have here := (Lower.has_join (scan q).greatest (atom b) t).mpr (.inl ((s.hi t).mpr mem))
    rwa [eq] at here
  · intro h
    apply Lower.equal (Lower.normal_join ..) (normal_atom b)
    intro t
    rw [Lower.has_join, s.hi]
    exact ⟨fun hit => hit.elim (h t) id, Or.inr⟩

theorem ambiguous_iff (ok : Bounded q.graph) (inside : q.start < q.graph.size) :
    (scan q).exact = none ↔
    ∃ ξ ζ t, Admissible q.cap ξ ∧ Admissible q.cap ζ ∧
      Denotes q ξ t ∧ ¬Denotes q ζ t := by
  have s := summary ok inside
  rw [separates, Range.exact]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have same := Lower.equal s.normL s.normH fun t => by
      rw [s.lo, s.hi]
      exact ⟨(extremes (cap_admissible _) t).1, fun hit => by
        apply Classical.byContradiction
        intro no
        exact hn ⟨t, hit, no⟩⟩
    rw [ite_eq_left same] at h
    contradiction
  · rintro ⟨t, hi, lo⟩
    apply ite_eq_right
    intro eq
    apply lo
    rw [← s.lo, eq, s.hi]
    exact hi

/-- Count stack pops, and one endpoint join pair per fresh vertex.
No factor depends on the number of assignments of child dictionaries. -/
theorem work (ok : Bounded q.graph) (inside : q.start < q.graph.size) :
    Region.pops q.graph q.start + (visit q.graph q.start).length ≤
      1 + SccProjection.Local.arcCount q.graph + q.graph.size := by
  apply Nat.add_le_add (Region.pop_bound ok inside)
  have h := Region.correct ok inside
  have cover : visit q.graph q.start ⊆ List.range q.graph.size :=
    fun _ mem => List.mem_range.mpr (((h.exact _).mp mem).lt ok inside)
  simpa using h.once.length_le_of_subset cover

end Yulang.UnifiedInference.AssociatedBounds
