import Yulang.GeneralDeclarativeI65I74G21PartialRepresentativeCheck546

/-! Compare the concrete predicates presented by finite occurrence lists.
The lists themselves need not be in the same order or have the same multiplicities. -/
namespace Yulang.G21OriginalKind535.SharedPlace546

variable {Occ : Type} [DecidableEq Occ]

def sameSupport (a b : List Occ) : Bool :=
  a.all (fun u => decide (u ∈ b)) && b.all (fun u => decide (u ∈ a))

theorem finite_support_comparison_is_exact_even_with_duplicate_occurrences
    (a b : List Occ) :
    sameSupport a b = true ↔ ∀ x, x ∈ a ↔ x ∈ b := by
  unfold sameSupport
  rw [Bool.and_eq_true]
  constructor
  · intro ⟨ab,ba⟩ x
    exact ⟨fun h => of_decide_eq_true (List.all_eq_true.mp ab x h),
      fun h => of_decide_eq_true (List.all_eq_true.mp ba x h)⟩
  · intro ext
    exact ⟨List.all_eq_true.mpr (fun x h => decide_eq_true ((ext x).mp h)),
      List.all_eq_true.mpr (fun x h => decide_eq_true ((ext x).mpr h))⟩

theorem a_negative_finite_support_comparison_has_a_named_occurrence
    (a b : List Occ) (bad : sameSupport a b = false) :
    ∃ x, (x ∈ a ∧ x ∉ b) ∨ (x ∈ b ∧ x ∉ a) := by
  classical
  apply Classical.byContradiction
  intro h
  have ext : ∀ x, x ∈ a ↔ x ∈ b := by
    intro x
    constructor
    · intro ha
      exact Classical.byContradiction (fun hb => h ⟨x,.inl ⟨ha,hb⟩⟩)
    · intro hb
      exact Classical.byContradiction (fun ha => h ⟨x,.inr ⟨hb,ha⟩⟩)
  have yes := (finite_support_comparison_is_exact_even_with_duplicate_occurrences a b).mpr ext
  rw [bad] at yes
  contradiction

structure FiniteEffectPair (Occ : Type) where
  incoming : List Occ
  outgoing : List Occ

def FiniteEffectPair.same (a b : FiniteEffectPair Occ) : Bool :=
  sameSupport a.incoming b.incoming && sameSupport a.outgoing b.outgoing

def FiniteEffectPair.meaning (a : FiniteEffectPair Occ) : (Occ → Prop) × (Occ → Prop) :=
  (fun x => x ∈ a.incoming, fun x => x ∈ a.outgoing)

theorem both_effect_slots_compare_by_their_actual_occurrence_predicates
    (a b : FiniteEffectPair Occ) :
    a.same b = true ↔ a.meaning = b.meaning := by
  unfold FiniteEffectPair.same FiniteEffectPair.meaning
  simp only [Bool.and_eq_true,finite_support_comparison_is_exact_even_with_duplicate_occurrences,Prod.mk.injEq]
  exact and_congr ⟨fun h => funext (fun x => propext (h x)),fun h x => Iff.of_eq (congrFun h x)⟩
    ⟨fun h => funext (fun x => propext (h x)),fun h x => Iff.of_eq (congrFun h x)⟩

theorem unequal_two_effects_have_a_concrete_input_or_output_occurrence
    (a b : FiniteEffectPair Occ) (no : a.same b = false) :
    ∃ x, ((x ∈ a.incoming ∧ x ∉ b.incoming) ∨ (x ∈ b.incoming ∧ x ∉ a.incoming)) ∨
      ((x ∈ a.outgoing ∧ x ∉ b.outgoing) ∨ (x ∈ b.outgoing ∧ x ∉ a.outgoing)) := by
  cases ha : sameSupport a.incoming b.incoming
  · obtain ⟨x,hx⟩ := a_negative_finite_support_comparison_has_a_named_occurrence _ _ ha
    exact ⟨x,.inl hx⟩
  · have hb : sameSupport a.outgoing b.outgoing = false := by simpa [FiniteEffectPair.same,ha] using no
    obtain ⟨x,hx⟩ := a_negative_finite_support_comparison_has_a_named_occurrence _ _ hb
    exact ⟨x,.inr hx⟩

end Yulang.G21OriginalKind535.SharedPlace546
