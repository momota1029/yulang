import ErrorRun665
import Yulang.I137C662Observer

namespace Dots.I137.C665.ErrorRun

def span (r : Range) : I137Observer662.Span := ⟨r.lo,r.hi⟩

def asRecord (frameOwner : Option Nat) (r : Range) : I137Observer662.Recovery :=
  ⟨frameOwner, span r⟩

theorem run_positive {a b : Nat} {ps : List Range} (h : Run a b ps) :
    a < b ∧ ∀ p ∈ ps, p.lo < p.hi := by
  induction h with
  | one b hb =>
    constructor
    · exact hb
    · intro p hp
      have e := List.mem_singleton.mp hp
      cases e
      exact hb
  | @append mid b ps hprev hmb ih =>
    constructor
    · exact Nat.lt_trans ih.1 hmb
    · intro p hp
      rcases List.mem_append.mp hp with head | last
      · exact ih.2 p head
      · have e := List.mem_singleton.mp last
        cases e
        exact hmb

theorem observer_record_exact (target r : Range) (pos : r.lo < r.hi)
    (owner : Nat) (frameOwner : Option Nat) :
    I137Observer662.Interferes (span target) owner (asRecord frameOwner r) ↔
      Interferes target r (some owner) frameOwner := by
  have ne : r.lo ≠ r.hi := by omega
  simp [I137Observer662.Interferes, I137Observer662.PhysicalTouch,
    span, asRecord, Interferes, Hits, ne, pos]

theorem observer_grouping_iff {a b : Nat} {ps : List Range} (h : Run a b ps)
    (target : Range) (ht : target.lo < target.hi) (owner : Nat) (frameOwner : Option Nat) :
    I137Observer662.Interferes (span target) owner (asRecord frameOwner ⟨a,b⟩) ↔
      ∃ p ∈ ps, I137Observer662.Interferes (span target) owner (asRecord frameOwner p) := by
  have pp := run_positive h
  rw [observer_record_exact _ _ pp.1, grouped_same_frame_interferes_iff h target ht]
  constructor
  · rintro ⟨p,hp,hit⟩
    exact ⟨p,hp,(observer_record_exact target p (pp.2 p hp) owner frameOwner).mpr hit⟩
  · rintro ⟨p,hp,hit⟩
    exact ⟨p,hp,(observer_record_exact target p (pp.2 p hp) owner frameOwner).mp hit⟩

theorem fuse_consecutive_safe {a b : Nat} {ps : List Range} (h : Run a b ps)
    (head tail : List I137Observer662.Recovery) (target : Range)
    (ht : target.lo < target.hi) (owner : Nat) (frameOwner : Option Nat) :
    I137Observer662.recoverySafe (some (head ++ [asRecord frameOwner ⟨a,b⟩] ++ tail))
        (span target) owner =
    I137Observer662.recoverySafe (some (head ++ ps.map (asRecord frameOwner) ++ tail))
        (span target) owner := by
  have group : I137Observer662.Interferes (span target) owner (asRecord frameOwner ⟨a,b⟩) ↔
      ∃ p ∈ ps, I137Observer662.Interferes (span target) owner (asRecord frameOwner p) :=
    observer_grouping_iff h _ ht _ _
  have yes : (I137Observer662.recoverySafe (some
      (head ++ [asRecord frameOwner ⟨a,b⟩] ++ tail)) (span target) owner = true) ↔
      (I137Observer662.recoverySafe (some
      (head ++ ps.map (asRecord frameOwner) ++ tail)) (span target) owner = true) := by
    rw [I137Observer662.recovery_safe_iff,I137Observer662.recovery_safe_iff]
    simp only [I137Observer662.RecoveryFree, Option.some.injEq]
    constructor
    · rintro ⟨rr, rfl, clean⟩
      refine ⟨_,rfl,?_⟩
      intro r hr bad
      rcases List.mem_append.mp hr with pref | he
      · rcases List.mem_append.mp pref with hh | hp
        · exact clean r (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hh)))) bad
        · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
          exact clean _ (by simp) (group.mpr ⟨p,hp',bad⟩)
      · exact clean r (List.mem_append.mpr (Or.inr he)) bad
    · rintro ⟨rr, rfl, clean⟩
      refine ⟨_,rfl,?_⟩
      intro r hr bad
      rcases List.mem_append.mp hr with pref | he
      · rcases List.mem_append.mp pref with hh | hp
        · exact clean r (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hh)))) bad
        · have e := List.mem_singleton.mp hp
          subst r
          obtain ⟨p,hp',hit⟩ := group.mp bad
          exact clean _ (List.mem_append.mpr (Or.inl
            (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨p,hp',rfl⟩))))) hit
      · exact clean r (List.mem_append.mpr (Or.inr he)) bad
  cases l : I137Observer662.recoverySafe (some (head ++ [asRecord frameOwner ⟨a,b⟩] ++ tail))
      (span target) owner <;>
    cases r : I137Observer662.recoverySafe (some (head ++ ps.map (asRecord frameOwner) ++ tail))
      (span target) owner <;> simp_all

#print axioms run_positive
#print axioms observer_record_exact
#print axioms observer_grouping_iff
#print axioms fuse_consecutive_safe
end Dots.I137.C665.ErrorRun
