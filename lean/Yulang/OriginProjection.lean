import Yulang.SchemeRow

/-!
Boundary registers each original tail id under its projected row. The input
`registered` keeps the original ids across all buckets, including those not
visited by this view. The extra trace follows the original incoming edges
from the requested row. No partition, representative or seed flags are trusted.
-/
namespace Yulang.OriginProjection
open BoundaryCut (Rows)
open SchemeRow (Mode Key Edge Tail Path)

def check (row : Nat) (incoming : Rows) (registered order : List Nat) (modes : List Mode) : Bool :=
  let expected := registered.filter order.contains
  let actual := modes.map Prod.fst
  ReachCertificate.check (BoundaryCut.row incoming) [row] order &&
    expected.all actual.contains && actual.all expected.contains

variable {row root : Nat} {incoming rows tails forwarded : Rows}
    {registered order region : List Nat} {modes : List Mode} {visible ops : List Key}

private theorem upstream (i : Nat) :
    ReachCertificate.Reaches (BoundaryCut.row incoming) [row] i ↔ Path (Edge incoming) i row := by
  constructor
  · intro seen
    induction seen with
    | seed mem => rw [List.mem_singleton.mp mem]; exact .refl _
    | step _ edge ih => exact .step edge ih
  · intro path
    induction path with
    | refl => exact .seed (by simp)
    | step edge _ ih => exact .step ih edge

theorem raw_of_check (h : check row incoming registered order modes = true) (origin : Nat) :
    origin ∈ modes.map Prod.fst ↔ origin ∈ registered ∧ Path (Edge incoming) origin row := by
  simp only [check, Bool.and_eq_true_iff, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨visited, complete⟩, sound⟩ := h
  have eq := show origin ∈ modes.map Prod.fst ↔ origin ∈ registered.filter order.contains from
    ⟨sound origin, complete origin⟩
  rw [eq, List.mem_filter, List.contains_iff_mem, ReachCertificate.exact_of_check visited, upstream]

/-- Compare the two sets of origins even when the root is an alias outside
the requested row's own strongly connected component. -/
theorem projection_iff (raw : check row incoming registered order modes = true)
    (view : SchemeRow.check row root rows tails forwarded region visible ops modes = true)
    (origin : Nat) :
    (∃ i, Path (Edge rows) i root ∧ Tail tails i origin) ↔
    origin ∈ registered ∧ Path (Edge incoming) origin row := by
  rw [← raw_of_check raw, List.mem_map]
  have emitted := (SchemeRow.exact_of_check view).2 origin
  constructor
  · intro reached
    classical
    obtain ⟨walk, mem⟩ := (emitted (decide (Path (Edge forwarded) origin row))).mpr
      ⟨reached, decide_eq_true_iff⟩
    exact ⟨_, mem, rfl⟩
  · rintro ⟨⟨_, b, walk⟩, mem, rfl⟩
    exact ((emitted b).mp ⟨walk, mem⟩).1

/-- Forwarding and inclusion both end at the original requested row. -/
theorem exact_of_checks (raw : check row incoming registered order modes = true)
    (view : SchemeRow.check row root rows tails forwarded region visible ops modes = true)
    (origin : Nat) (forward : Bool) :
    (∃ walk, (origin, forward, walk) ∈ modes) ↔
      origin ∈ registered ∧ Path (Edge incoming) origin row ∧
      (forward = true ↔ Path (Edge forwarded) origin row) := by
  rw [(SchemeRow.exact_of_check view).2, projection_iff raw view, and_assoc]

end Yulang.OriginProjection
