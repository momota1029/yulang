import Std

namespace Dots.I137.C665.ErrorRun

/-- Contents of one already selected unsuppressed CST frame. -/
structure Range where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

def Hits (target part : Range) : Prop :=
  part.lo < target.hi ∧ target.lo < part.hi

def Interferes (target part : Range) (targetOwner frameOwner : Option Nat) : Prop :=
  (targetOwner.isSome = true ∧ frameOwner = targetOwner) ∨ Hits target part

/-- The inductive run describes only successful appends: every fragment is
positive, and the next start is exactly the previous end. A separator,
including a zero-width child, is never represented by an append. -/
inductive Run (start : Nat) : Nat → List Range → Prop
  | one (end_ : Nat) (h : start < end_) : Run start end_ [⟨start,end_⟩]
  | append {mid end_ : Nat} {parts : List Range}
      (prev : Run start mid parts) (h : mid < end_) :
      Run start end_ (parts ++ [⟨mid,end_⟩])

theorem two_adjacent_hits_iff (target : Range) (ht : target.lo < target.hi)
    (a b c : Nat) (hab : a < b) (hbc : b < c) :
    Hits target ⟨a,c⟩ ↔ Hits target ⟨a,b⟩ ∨ Hits target ⟨b,c⟩ := by
  change (a < target.hi ∧ target.lo < c) ↔
    (a < target.hi ∧ target.lo < b) ∨ (b < target.hi ∧ target.lo < c)
  omega

theorem grouped_hits_iff {a b : Nat} {parts : List Range}
    (run : Run a b parts) (target : Range) (ht : target.lo < target.hi) :
    Hits target ⟨a,b⟩ ↔ ∃ p ∈ parts, Hits target p := by
  induction run with
  | one end_ hab => simp
  | @append mid end_ parts prev h ih =>
    have hp : a < mid := by
      clear ih h target ht
      induction prev with
      | one end_ hp => exact hp
      | append _ h hp => exact Nat.lt_trans hp h
    rw [two_adjacent_hits_iff target ht _ _ _ hp h, ih]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · intro h0
      rcases h0 with ⟨p, hp, hits⟩ | hits
      · exact ⟨p, Or.inl hp, hits⟩
      · exact ⟨_, Or.inr rfl, hits⟩
    · rintro ⟨p, hp | hp, hits⟩
      · exact Or.inl ⟨p,hp,hits⟩
      · subst p
        exact Or.inr hits

theorem run_nonempty {a b : Nat} {parts : List Range} (run : Run a b parts) :
    ∃ p, p ∈ parts := by
  cases run with
  | one => exact ⟨_, List.mem_cons_self⟩
  | append => exact ⟨_, List.mem_append_right _ List.mem_cons_self⟩

theorem grouped_same_frame_interferes_iff {a b : Nat} {parts : List Range}
    (run : Run a b parts) (target : Range) (ht : target.lo < target.hi)
    (targetOwner frameOwner : Option Nat) :
    Interferes target ⟨a,b⟩ targetOwner frameOwner ↔
      ∃ p ∈ parts, Interferes target p targetOwner frameOwner := by
  rw [Interferes, grouped_hits_iff run target ht]
  constructor
  · rintro (same | ⟨p,hp,hits⟩)
    · obtain ⟨p,hp⟩ := run_nonempty run
      exact ⟨p,hp,Or.inl same⟩
    · exact ⟨p,hp,Or.inr hits⟩
  · rintro ⟨p,hp,same | hits⟩
    · exact Or.inl same
    · exact Or.inr ⟨p,hp,hits⟩

/-- Empty caller window is the exact adjacency failure case. -/
theorem empty_target_counterexample :
    Hits ⟨1,1⟩ ⟨0,2⟩ ∧ ¬ Hits ⟨1,1⟩ ⟨0,1⟩ ∧ ¬ Hits ⟨1,1⟩ ⟨1,2⟩ := by
  simp [Hits]

/-- A gap must not be filled in just because the ranges share a frame. -/
theorem nonadjacent_counterexample :
    Hits ⟨1,2⟩ ⟨0,3⟩ ∧ ¬ Hits ⟨1,2⟩ ⟨0,1⟩ ∧ ¬ Hits ⟨1,2⟩ ⟨2,3⟩ := by
  simp [Hits]

#print axioms two_adjacent_hits_iff
#print axioms grouped_hits_iff
#print axioms run_nonempty
#print axioms grouped_same_frame_interferes_iff
#print axioms empty_target_counterexample
#print axioms nonadjacent_counterexample

end Dots.I137.C665.ErrorRun
