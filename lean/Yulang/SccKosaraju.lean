import Yulang.SccGather

/-! Dependency-first Kosaraju partitioning. First finish the transpose.
Then, on the original graph, skip marked leaders and collect each new
component with an explicit stack. No certificate is an algorithm input. -/
namespace Yulang.UnifiedInference.SccProjection.Kosaraju

open Sweep (Group Schedule extend)
variable {g : Graph}

private def drive (g : Graph) : List Nat → Seen → List Group → List Group
  | [], _, acc => acc.reverse
  | i :: rest, seen, acc =>
    if i ∈ seen then drive g rest seen acc else
      let (after, group) := gather g seen i
      drive g rest after (group :: acc)

def partition (g : Graph) : List Group :=
  drive g (finish (reverse g)) ∅ []

private theorem drive_ok (valid : Bounded g) (xs : List Nat)
    (order : Ordered (reverse g) xs) (distinct : xs.Nodup)
    (bounded : ∀ i ∈ xs, i < g.size)
    {done : Nat → Prop} {seen : Seen} (closed : Closed g done) (aligned : Aligned done seen)
    (cover : ∀ i, i < g.size → ¬done i → i ∈ xs) (acc : List Group) :
    ∃ more, drive g xs seen acc = acc.reverse ++ more ∧ Schedule g done more := by
  induction xs generalizing done seen acc with
  | nil =>
    refine ⟨[], by simp [drive], .complete ?_⟩
    intro i hi
    by_cases yes : done i
    · exact yes
    · cases cover i hi yes
  | cons i xs ih =>
    have head := bounded i (.head _)
    have rest : ∀ j ∈ xs, j < g.size := fun j m => bounded j (.tail _ m)
    obtain ⟨first, once⟩ := List.nodup_cons.mp distinct
    have suffix : Ordered (reverse g) xs := by cases order; assumption
    rw [drive]
    split
    · rename_i hit
      refine ih suffix once rest closed aligned ?_ acc
      intro j hj fresh
      exact (List.mem_cons.mp (cover j hj fresh)).resolve_left
        (fun eq => fresh (eq.symm ▸ (aligned _).mp hit))
    · rename_i fresh
      have step := gather_ok valid aligned closed head fresh
        (fun _ path => sink valid order first cover closed head path)
      have leader : (gather g seen i).2.leader = i := by simp [gather]
      generalize gather g seen i = found at *
      obtain ⟨after, a⟩ := found
      obtain ⟨ready, nextIndex, nextClosed⟩ := step
      have nextCover (j) (hj : j < g.size) (new : ¬extend done a j) : j ∈ xs := by
        have missed : ¬done j := fun old => new (.inl old)
        apply (List.mem_cons.mp (cover j hj missed)).resolve_left
        intro same
        subst j
        change a.leader = i at leader
        exact new (.inr ((ready.exact i).mpr (by rw [leader]; exact Mutual.refl _ _)))
      obtain ⟨more, eq, ok⟩ := ih suffix once rest nextClosed nextIndex nextCover (a :: acc)
      exact ⟨a :: more, by simpa using eq, .more ready ok⟩

/-- All original vertices are covered, each group is exactly one SCC,
and every external dependency was processed earlier. -/
theorem schedule (valid : Bounded g) : Schedule g (fun _ => False) (partition g) := by
  have order := finish_ok (reverse_bounded valid)
  have bounded := order.bounded
  have complete := order.complete
  rw [reverse_size] at bounded complete
  have aligned : Aligned (fun _ => False) ∅ := by simp [Aligned]
  obtain ⟨more, eq, ready⟩ := drive_ok valid _ order.order order.distinct bounded
    (by intro a b h; contradiction) aligned (fun i hi _ => complete i hi) []
  change partition g = more at eq
  exact eq.symm ▸ ready

end Yulang.UnifiedInference.SccProjection.Kosaraju
