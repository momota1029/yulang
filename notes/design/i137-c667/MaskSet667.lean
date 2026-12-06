import MaskedDelimiter667

namespace Dots.I137.C667.Mask

def clearFor (zones : List Range) (token : Range) : Bool :=
  zones.all (fun z => classify z token == .outside)

def disjoint (zone token : Range) : Prop :=
  token.hi ≤ zone.lo ∨ zone.hi ≤ token.lo

theorem clear_exact (zones : List Range) (token : Range) :
    clearFor zones token = true ↔ ∀ z ∈ zones, disjoint z token := by
  simp [clearFor,List.all_eq_true,classify_outside_exact,disjoint]

def clearCandidates (raw needle : List UInt8) (zones : List Range) : List Nat :=
  (candidates raw needle).filter (fun i => clearFor zones (candidateRange needle i))

theorem clear_candidates_exact (raw needle : List UInt8) (zones : List Range) (i : Nat) :
    i ∈ clearCandidates raw needle zones ↔
    occursAt raw needle i ∧ ∀ z ∈ zones, disjoint z (candidateRange needle i) := by
  simp [clearCandidates,candidates_exact,clear_exact]

theorem append_masks_is_conjunction (a b : List Range) (token : Range) :
    clearFor (a++b) token = (clearFor a token && clearFor b token) := by
  simp [clearFor,List.all_append]

theorem mask_membership_invariance (a b : List Range) (t : Range)
    (same : ∀ z, z ∈ a ↔ z ∈ b) : clearFor a t = clearFor b t := by
  apply Bool.eq_iff_iff.mpr
  rw [clear_exact,clear_exact]
  constructor
  · intro h z g
    exact h z ((same z).mpr g)
  · intro h z g
    exact h z ((same z).mp g)

theorem clear_mask_candidates_order_independent (raw needle : List UInt8) (a b : List Range)
    (same : ∀ z, z ∈ a ↔ z ∈ b) : clearCandidates raw needle a = clearCandidates raw needle b := by
  unfold clearCandidates
  congr 1
  funext i
  exact mask_membership_invariance _ _ _ same

theorem adding_mask_can_only_remove (raw needle : List UInt8) (a b : List Range) (i : Nat)
    (h : i ∈ clearCandidates raw needle (a++b)) :
    i ∈ clearCandidates raw needle a ∧ i ∈ clearCandidates raw needle b := by
  obtain ⟨source,all⟩ := (clear_candidates_exact _ _ _ _).mp h
  exact ⟨(clear_candidates_exact _ _ _ _).mpr
    ⟨source,fun z mem => all z (List.mem_append_left _ mem)⟩,
    (clear_candidates_exact _ _ _ _).mpr ⟨source,fun z mem => all z (List.mem_append_right _ mem)⟩⟩

theorem no_borrowing_across_adjacent_zones (lo cut hi : Nat) (t : Range)
    (st : lo ≤ t.lo) (enter : t.lo < cut) (leave : cut < t.hi) (en : t.hi ≤ hi) :
    clearFor [⟨lo,cut⟩,⟨cut,hi⟩] t = false ∧
    classify ⟨lo,cut⟩ t = .crossing ∧ classify ⟨cut,hi⟩ t = .crossing := by
  have left : classify ⟨lo,cut⟩ t = .crossing := by
    apply (classify_crossing_exact _ _).mpr
    dsimp
    constructor
    · rintro (l|r) <;> omega
    · rintro ⟨a,b⟩; omega
  have right : classify ⟨cut,hi⟩ t = .crossing := by
    apply (classify_crossing_exact _ _).mpr
    dsimp
    constructor
    · rintro (l|r) <;> omega
    · rintro ⟨a,b⟩; omega
  exact ⟨by simp [clearFor,left],left,right⟩

theorem conservative_mask_enlargement (small large token : Range)
    (lo : large.lo ≤ small.lo) (hi : small.hi ≤ large.hi)
    (h : classify large token = .outside) : classify small token = .outside := by
  apply (classify_outside_exact _ _).mpr
  rcases (classify_outside_exact _ _).mp h with l|r
  · exact Or.inl (Nat.le_trans l lo)
  · exact Or.inr (Nat.le_trans hi r)

#print axioms clear_exact
#print axioms clear_candidates_exact
#print axioms append_masks_is_conjunction
#print axioms mask_membership_invariance
#print axioms clear_mask_candidates_order_independent
#print axioms adding_mask_can_only_remove
#print axioms no_borrowing_across_adjacent_zones
#print axioms conservative_mask_enlargement

end Dots.I137.C667.Mask
