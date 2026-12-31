import Yulang.ScalarShare

/-! A negative occurrence may introduce a new parameter between two
scalar projections. The graph (including capture cuts) and concrete
lower bounds stay fixed. A handle is interpreted by its bucket indices,
with repetitions allowed. The implementation need not enumerate them. -/
namespace Yulang.ProjectionSupport

open UnifiedInference.SccProjection
open UnifiedInference.SccProjection.Region
open UnifiedInference.AssociatedBounds.OutputShare (Frontier)
open ScalarShare

abbrev Names := Nat → List Nat
abbrev Summary := List Nat × Lower

def buckets (p : Names) : Arena (List Nat) where
  params := p
  read xs := xs.flatMap p
  empty := []
  leaf i := [i]
  join := List.append
  nil := rfl
  one := by simp
  both := by simp

def Entry (g : Graph) (b : Array Lower) (p : Names) (i : Nat) (s : Summary) : Prop :=
  (∀ j ∈ s.1, j ∈ visit g i) ∧ Correct (buckets p) b (visit g i) s

/-- Even a vertex without a bucket belongs to the support of its cone. -/
def Valid (g : Graph) (b : Array Lower) (p : Names)
    (seen : Nat → Prop) (saved : Nat → Summary) : Prop :=
  ∀ i, seen i → (∀ j ∈ visit g i, seen j) ∧ Entry g b p i (saved i)

def add (p : Names) (atId name : Nat) : Names :=
  fun j => if j = atId then p j ++ [name] else p j

def retain (seen : Nat → Prop) (atId : Nat) : Nat → Prop :=
  fun j => ¬ seen atId ∧ seen j

variable {g : Graph} {b : Array Lower} {p : Names}
  {seen : Nat → Prop} {saved : Nat → Summary}

theorem Valid.add_name (h : Valid g b p seen saved) (atId name : Nat) :
    Valid g b (add p atId name) (retain seen atId) saved := by
  rintro i ⟨miss, old⟩
  obtain ⟨closed, support, ids, bounds⟩ := h i old
  have same (j) (hj : j ∈ visit g i) : add p atId name j = p j := by
    have ne : j ≠ atId := fun e => miss (e ▸ closed j hj)
    simp [add, ne]
  refine ⟨fun j hj => ⟨miss, closed j hj⟩, support, fun k => ?_, bounds⟩
  simp only [buckets, List.mem_flatMap] at ids ⊢
  refine Iff.trans ?_ ((ids k).trans ?_)
  · exact exists_congr fun j => and_congr_right fun hj => by rw [same j (support j hj)]
  · exact exists_congr fun j => and_congr_right fun hj => by rw [same j hj]

private theorem union_subset (x y : List Nat) (j : Nat)
    (h : j ∈ (buckets p).union x y) : j ∈ x ∨ j ∈ y := by
  unfold Arena.union at h
  split at h
  · exact .inr h
  · split at h
    · exact .inl h
    · exact List.mem_append.mp h

private theorem scan_subset (fresh : List Nat) :
    ∀ j ∈ (scan (buckets p) b fresh).1, j ∈ fresh := by
  simp only [scan]
  induction fresh with
  | nil => exact fun _ h => False.elim (List.not_mem_nil h)
  | cons i xs ih =>
    intro j hj
    rcases union_subset _ _ _ hj with h | h
    · unfold Arena.term at h
      split at h
      · exact False.elim (List.not_mem_nil h)
      · exact List.mem_cons.mpr (.inl (List.mem_singleton.mp h))
    · exact List.mem_cons.mpr (.inr (ih j h))

private theorem reuse_subset (fresh roots : List Nat)
    (entries : ∀ i ∈ roots, Entry g b p i (saved i)) :
    ∀ j ∈ (reuse (buckets p) b fresh roots saved).1,
      j ∈ roots.flatMap (visit g) ++ fresh := by
  induction roots with
  | nil => exact scan_subset _
  | cons i roots ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp entries
    rw [List.flatMap_cons, List.append_assoc, reuse, List.foldr_cons, ← reuse]
    intro j hj
    exact List.mem_append.mpr ((union_subset _ _ _ hj).imp (first.1 j) (ih rest j))

/-- Apply after any number of negative scans. The result is itself
supported by the visited region and agrees with a fresh projection. -/
theorem reuse_exact {start : Nat} {fresh roots : List Nat}
    (cache : Valid g b p seen saved) (hit : ∀ i ∈ roots, seen i)
    (front : Frontier g start fresh roots) (ok : Bounded g) (inside : start < g.size) :
    let out := reuse (buckets p) b fresh roots saved
    Entry g b p start out ∧
    (compactIds (out.1.flatMap p), out.2) =
      (compactIds ((visit g start).flatMap p), readLower b (visit g start)) := by
  have entries := fun i hi => (cache i (hit i hi)).2
  have correct := fun i hi => (entries i hi).2
  exact ⟨⟨fun j hj => (front.cover ok inside j).mp (reuse_subset fresh roots entries j hj),
          reuse_cache _ _ correct front ok inside⟩,
        ScalarShare.reuse_exact _ _ correct front ok inside⟩

/-- A previously unnamed bucket can change an old answer. A test of
only the vertices carrying names would therefore be insufficient. -/
theorem fresh_changes {i atId name : Nat} (reach : atId ∈ visit g i)
    (newName : name ∉ (visit g i).flatMap p) :
    compactIds ((visit g i).flatMap (add p atId name)) ≠
      compactIds ((visit g i).flatMap p) := by
  intro eq
  have mem : name ∈ compactIds ((visit g i).flatMap (add p atId name)) :=
    (compactIds_mem ..).mpr (List.mem_flatMap.mpr ⟨atId, reach, by simp [add]⟩)
  rw [eq, compactIds_mem] at mem
  exact newName mem

end Yulang.ProjectionSupport
