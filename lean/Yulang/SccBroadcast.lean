import Yulang.SccRegion
import Yulang.SccSweep

/-! Mark every original vertex that can reach at least one designated
vertex. A single reverse walk starts at a fresh vertex with an edge to
each seed. The last vertex is outside the result array. Several seed
predicates on one graph can share the same transpose. -/
namespace Yulang.UnifiedInference.SccProjection.Broadcast

open Components (transpose transpose_edge transpose_path)

private def starts (rev : Graph) (seed : Nat → Bool) :=
  (List.range rev.size).filter seed

private def augmented (rev : Graph) (seed : Nat → Bool) :=
  rev.push (starts rev seed)

def fromTranspose (rev : Graph) (seed : Nat → Bool) : Array Bool :=
  let reached := Region.visit (augmented rev seed) rev.size
  Sweep.mark (Array.replicate rev.size false) reached true

def marks (g : Graph) (seed : Nat → Bool) : Array Bool :=
  fromTranspose (transpose g) seed

variable {g rev : Graph}

private theorem reversed (ok : Bounded g) : Bounded (transpose g) := by
  intro a b edge
  rw [show (transpose g).size = g.size from Components.size_scatter ..]
  exact source_lt ((transpose_edge ok).mp edge)

private theorem bounded (seed : Nat → Bool) (ok : Bounded rev) :
    Bounded (augmented rev seed) := by
  intro a b edge
  rw [augmented, Array.size_push]
  rw [next, augmented, Array.getElem?_push] at edge
  split at edge
  · exact Nat.lt_succ_of_lt (List.mem_range.mp (List.mem_filter.mp edge).1)
  · exact Nat.lt_succ_of_lt (ok (show b ∈ next rev a from edge))

@[simp] theorem fromTranspose_size (rev : Graph) (seed : Nat → Bool) :
    (fromTranspose rev seed).size = rev.size :=
  (Sweep.mark_spec ..).1.trans Array.size_replicate

@[simp] theorem size (g : Graph) (seed : Nat → Bool) :
    (marks g seed).size = g.size :=
  (fromTranspose_size ..).trans (Components.size_scatter ..)

theorem marked {g : Graph} {i : Nat} (seed : Nat → Bool) (ok : Bounded g) (hi : i < g.size) :
    ((marks g seed)[i]?.getD false) = true ↔ ∃ j, Path g i j ∧ seed j = true := by
  have same : (transpose g).size = g.size := Components.size_scatter ..
  have valid : i < (transpose g).size := same.symm ▸ hi
  have walk := Region.correct (bounded seed (reversed ok)) (by simp [augmented] :
    (transpose g).size < (augmented (transpose g) seed).size)
  have routes : i ∈ Region.visit (augmented (transpose g) seed) (transpose g).size ↔
      ∃ j ∈ starts (transpose g) seed, Path (transpose g) j i := by
    rw [walk.exact, ← mem_reachable]
    exact Local.flood_iff valid
  rw [marks, fromTranspose, (Sweep.mark_spec ..).2]
  simp only [Array.size_replicate, valid, and_true]
  split
  · rename_i mem
    obtain ⟨j, start, path⟩ := routes.mp mem
    exact iff_of_true rfl ⟨j, (transpose_path ok).mp path, (List.mem_filter.mp start).2⟩
  · rename_i miss
    refine iff_of_false (by simp [valid]) ?_
    rintro ⟨j, path, seedAt⟩
    have bound : j < (transpose g).size := same.symm ▸ path.lt ok hi
    exact miss (routes.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr bound, seedAt⟩,
      (transpose_path ok).mpr path⟩)

/-- Count every popped item, including duplicates and the start vertex. -/
def pops (g : Graph) (seed : Nat → Bool) :=
  Region.pops (augmented (transpose g) seed) (transpose g).size

theorem pop_bound (seed : Nat → Bool) (ok : Bounded g) :
    pops g seed ≤ g.size + Local.arcCount g + 1 := by
  have bound := Region.pop_bound (bounded seed (reversed ok)) (by simp [augmented] :
    (transpose g).size < (augmented (transpose g) seed).size)
  have edges : Local.arcCount (augmented (transpose g) seed) =
      Local.arcCount (transpose g) + (starts (transpose g) seed).length := by
    simp [Local.arcCount, augmented]
  have count : (starts (transpose g) seed).length ≤ g.size := by
    simpa [starts, transpose] using List.length_filter_le seed (List.range (transpose g).size)
  unfold pops
  have := Local.transpose_le g
  omega

end Yulang.UnifiedInference.SccProjection.Broadcast
