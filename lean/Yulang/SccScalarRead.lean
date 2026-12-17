import Yulang.SccRegionRead
import Yulang.SccScalarBound

/-! Scalar lower bounds are merged in place at each representative
before walking a signature. The source slot may already hold earlier
updates. Idempotence of the representative map prevents those updates
from escaping to an unrelated slot. -/
namespace Yulang.UnifiedInference.SccProjection.Region

open Lower (Tag Has)
variable {t : Trace}

def lower (a : Array Lower) (i : Nat) := a[i]?.getD Lower.empty

private def merge (t : Trace) (a : Array Lower) (i : Nat) :=
  a.modify (t.root i) (fun b => b.join (lower a i))

def propagate (t : Trace) (a : Array Lower) :=
  (List.range t.before.size).foldl (merge t) a

private theorem merge_at (a : Array Lower) {i : Nat} (lt : t.root i < a.size)
    (j : Nat) (tag : Tag) :
    Has (lower (merge t a i) j) tag ↔
      Has (lower a j) tag ∨ t.root i = j ∧ Has (lower a i) tag := by
  by_cases eq : t.root i = j
  · subst j
    simp [lower, merge, Array.getElem_modify, lt, Lower.has_join]
  · simp [lower, merge, Array.getElem?_modify, eq]

private theorem steps (h : Local.Laws t) (xs : List Nat) (valid : ∀ i ∈ xs, i < t.before.size)
    (a : Array Lower) (size : a.size = t.before.size) (j : Nat) (tag : Tag) :
    Has (lower (xs.foldl (merge t) a) j) tag ↔
      Has (lower a j) tag ∨ ∃ i ∈ xs, t.root i = j ∧ Has (lower a i) tag := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    have hx := valid _ (.head _)
    have lt : t.root x < a.size := by rw [size]; exact (Local.shape_bounds h.bounds).2.1 x hx
    rw [List.foldl_cons, ih (fun i m => valid _ (.tail _ m)) (merge t a x)
      (Array.size_modify.trans size)]
    simp only [merge_at a lt, List.mem_cons]
    constructor
    · rintro ((old | direct) | ⟨i, mem, same, old | ⟨eq, hit⟩⟩)
      · exact .inl old
      · exact .inr ⟨x, .inl rfl, direct⟩
      · exact .inr ⟨i, .inr mem, same, old⟩
      · have atRoot : t.root x = j := by
          rw [← same, ← eq, h.root_fixed hx]
        exact .inr ⟨x, .inl rfl, atRoot, hit⟩
    · rintro (old | ⟨i, rfl | mem, same, hit⟩)
      · exact .inl (.inl old)
      · exact .inl (.inr ⟨same, hit⟩)
      · exact .inr ⟨i, mem, same, .inl hit⟩

theorem propagated (ok : Local.check t) {a : Array Lower} (size : a.size = t.before.size)
    (j : Nat) (tag : Tag) :
    Has (lower (propagate t a) j) tag ↔
      Has (lower a j) tag ∨ ∃ i < t.before.size, t.root i = j ∧ Has (lower a i) tag := by
  simpa [propagate] using steps (Local.check_iff.mp ok) (List.range t.before.size)
    (fun _ m => List.mem_range.mp m) a size j tag

def readLower (a : Array Lower) (xs : List Nat) :=
  xs.foldl (fun b i => b.join (lower a i)) Lower.empty

private theorem fold_ok (a : Array Lower) (xs : List Nat) (init : Lower)
    (normal : init.Normal) :
    let result := xs.foldl (fun b i => b.join (lower a i)) init
    result.Normal ∧ ∀ tag, Has result tag ↔ Has init tag ∨ ∃ i ∈ xs, Has (lower a i) tag := by
  induction xs generalizing init with
  | nil => simp [normal]
  | cons i xs ih =>
    obtain ⟨done, found⟩ := ih _ (Lower.normal_join init (lower a i))
    refine ⟨done, ?_⟩
    intro tag
    rw [List.foldl_cons, found, Lower.has_join]
    simp [or_assoc]

private theorem read_ok (a : Array Lower) (xs : List Nat) :
    (readLower a xs).Normal ∧ ∀ tag, Has (readLower a xs) tag ↔ ∃ i ∈ xs, Has (lower a i) tag := by
  simpa [readLower, Lower.has_empty] using fold_ok a xs _ Lower.normal_empty

/-- The input bitmap in collapse_cycles retains every nonempty lower
bound. It may include other vertices, such as open parameters. -/
def Seeded (t : Trace) (a : Array Lower) :=
  ∀ i, i < t.before.size → lower a i ≠ Lower.empty → i ∈ t.seeds

theorem lower_exact (ok : Local.check t) {a : Array Lower} (size : a.size = t.before.size)
    (seeded : Seeded t a) (i : Fin t.before.size) (tag : Tag) :
    Has (readLower (propagate t a) (region t i)) tag ↔
      ∃ s, Path t.before i s ∧ Has (lower a s) tag := by
  have laws := Local.check_iff.mp ok
  have walk := region_ok (Local.accepts ok) i
  have valid := (Local.shape_bounds laws.bounds).1
  rw [(read_ok _ _).2]
  constructor
  · rintro ⟨k, mem, hit⟩
    have path : Path t.after (t.root i) k := (walk.exact _).mp mem
    rcases (propagated ok size k tag).mp hit with old | ⟨s, lt, eq, old⟩
    · have toward := (Local.interior_path t (laws.inward _ i.isLt)).1
      exact ⟨k, toward.trans (laws.lift path), old⟩
    · have seed := seeded s lt (fun eq => Lower.has_empty tag (eq ▸ old))
      exact ⟨s, (laws.paths i.isLt seed).mpr (eq.symm ▸ path), old⟩
  · rintro ⟨s, path, hit⟩
    have lt := path.lt valid i.isLt
    have seed := seeded s lt (fun eq => Lower.has_empty tag (eq ▸ hit))
    exact ⟨_, (walk.exact _).mpr ((laws.paths i.isLt seed).mp path),
      (propagated ok size _ tag).mpr (.inr ⟨s, lt, rfl, hit⟩)⟩

/-- The original query performs no collapse. -/
def original (t : Trace) (entries : List (Nat × Nat)) (a : Array Lower)
    (i : Fin t.before.size) : List Nat × Lower :=
  let found := reachable t.before i
  (compactIds ((entries.filter fun e => found.contains e.1).map Prod.snd),
   readLower a (visit t.before i))

/-- Prepare the sparse name index and propagate the bounds just once.
Use one region for both the variable IDs and the stored lower bounds. -/
def scalar (t : Trace) (entries : List (Nat × Nat)) (a : Array Lower) :
    Fin t.before.size → List Nat × Lower :=
  let names := index t entries
  let merged := propagate t a
  fun i =>
    let ks := region t i
    (compactIds (ks.flatMap (get names)), readLower merged ks)

/-- Equality of the resulting sorted IDs and the concrete stored bound.
The order of the region and the multiplicity of registrations are immaterial. -/
theorem scalar_eq (ok : Local.check t) {entries : List (Nat × Nat)} (live : Registered t entries)
    {a : Array Lower} (size : a.size = t.before.size) (seeded : Seeded t a) :
    scalar t entries a = original t entries a := by
  funext i
  apply Prod.ext
  · exact compactIds_perm (project_perm (Local.accepts ok) live i)
  · have visitBefore := correct (Local.shape_bounds (Local.check_iff.mp ok).bounds).1 i.isLt
    apply Lower.equal (read_ok _ _).1 (read_ok _ _).1
    intro tag
    exact (lower_exact ok size seeded i tag).trans (by
      rw [(read_ok _ _).2]
      simp only [visitBefore.exact])

/-- A batch prepares one index and updates one lower slot per vertex.
Each request adds a lower lookup per visited vertex to the traversal
and bucket scans. Sorting costs and hash-table operations are not timed. -/
def scalarScans (t : Trace) (entries : List (Nat × Nat)) (queries : List (Fin t.before.size)) :=
  entries.length + t.before.size +
    (queries.map fun i => scans t entries i + (region t i).length).sum

theorem scalar_bound (ok : Local.check t) (entries : List (Nat × Nat))
    (queries : List (Fin t.before.size)) :
    scalarScans t entries queries ≤ entries.length + t.before.size +
      queries.length * (1 + Local.arcCount t.after + 2 * t.after.size + entries.length) := by
  have accepted := Local.accepts ok
  apply Nat.add_le_add_left
  induction queries with
  | nil => simp
  | cons i rest ih =>
    have := region_size accepted i
    have := scan_bound accepted entries i
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

end Yulang.UnifiedInference.SccProjection.Region
