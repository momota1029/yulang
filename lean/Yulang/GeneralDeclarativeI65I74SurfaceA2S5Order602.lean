import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Goal602

/-! An ordered physical roster is uniquely determined by its seat
relation. This is independent of whether a lowerer computes that list. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5

theorem sorted_physical_rosters_with_the_same_seats_are_equal
    {xs ys : List Seat}
    (sx : xs.Pairwise (fun a b => a.ordinal < b.ordinal))
    (sy : ys.Pairwise (fun a b => a.ordinal < b.ordinal))
    (mem : ∀ s, s ∈ xs ↔ s ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs => have h := (mem b).mpr (by simp); simp at h
  | cons a as ih =>
    cases ys with
    | nil => have h := (mem a).mp (by simp); simp at h
    | cons b bs =>
      have bx : b ∈ a::as := (mem b).mpr (by simp)
      have ay : a ∈ b::bs := (mem a).mp (by simp)
      obtain ⟨ax,ox⟩ := List.pairwise_cons.mp sx
      obtain ⟨byy,oy⟩ := List.pairwise_cons.mp sy
      have head : a = b := by
        by_cases h : a = b
        · exact h
        · have ab := ax b ((List.mem_cons.mp bx).resolve_left (Ne.symm h))
          have ba := byy a ((List.mem_cons.mp ay).resolve_left h)
          omega
      subst b
      have tail : ∀ s, s ∈ as ↔ s ∈ bs := by
        intro s
        by_cases h : s = a
        · subst s
          exact ⟨fun x => False.elim (Nat.lt_irrefl _ (ax _ x)),
            fun y => False.elim (Nat.lt_irrefl _ (byy _ y))⟩
        · simpa only [List.mem_cons,h,false_or] using mem s
      exact congrArg (List.cons a) (ih ox oy tail)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
