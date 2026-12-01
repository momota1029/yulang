import Yulang.GeneralDeclarativeI65I74G08PlainNominalDisjoint517
import Yulang.GeneralDeclarativeI65I74G08OutputNames518

set_option maxHeartbeats 20000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open GeneralDeclarationPatterns 
open GeneralDeclarations (Declaration DeclarationChecked Clause)

theorem any_plain_payload_that_normalizes_to_one_variable_uses_only_that_name518
    (t : PlainTagTree517) (n : Nat) (same : wholePlainPayloadPattern517 t = .var n) :
    ∀ k ∈ t.binders, k = n := by
  induction t with
  | binder k =>
    intro x hx
    have xk := List.mem_singleton.mp hx
    exact xk.trans (Pattern.var.inj same)
  | merge l r hl hr =>
    by_cases repeated : wholePlainPayloadPattern517 l = wholePlainPayloadPattern517 r
    · have left : wholePlainPayloadPattern517 l = .var n := by
        simpa only [wholePlainPayloadPattern517,mergePayload,ite_eq_left repeated] using same
      have right := repeated.symm.trans left
      intro k hk
      rcases List.mem_append.mp hk with hk|hk
      · exact hl left k hk
      · exact hr right k hk
    · simp [wholePlainPayloadPattern517,mergePayload,repeated] at same

theorem a_plain_group_with_two_distinct_names_keeps_a_residual_join_in_the_old_counter518
    (t : PlainTagTree517) (tag a b : Nat)
    (ha : a ∈ t.binders) (hb : b ∈ t.binders) (distinct : a ≠ b) :
    covered (normalize (authoredPlainTagTree517 tag t)) = false := by
  rw [every_plain_group_normalizes_to_the_same_tag_with_its_whole_plain_formula517]
  have shape := whole_plain_formula_has_no_nominal_constructor517 t
  generalize eq : wholePlainPayloadPattern517 t = payload at *
  cases shape with
  | binder n =>
    have only := any_plain_payload_that_normalizes_to_one_variable_uses_only_that_name518 t n eq
    exact False.elim (distinct ((only a ha).trans (only b hb).symm))
  | join _ _ => rfl

private theorem normalization_preserves_each_literal_pattern_index518
    (P : List Pattern) (i : Nat) (p : Pattern) (known : P[i]? = some p) :
    (normalizeArgs P)[i]? = some (normalize p) := by
  induction P generalizing i with
  | nil => simp at known
  | cons first rest ih =>
    cases i with
    | zero =>
      simp at known
      cases known
      rfl
    | succ i =>
      exact ih i known

private theorem if_the_old_coverage_list_passes_each_literal_slot_passes518
    (P : List Pattern) (i : Nat) (p : Pattern)
    (known : P[i]? = some p) (ready : coveredArgs P = true) :
    covered p = true := by
  induction P generalizing i with
  | nil => simp at known
  | cons first rest ih =>
    have both : covered first = true ∧ coveredArgs rest = true := Bool.and_eq_true_iff.mp ready
    cases i with
    | zero =>
      simp at known
      exact known ▸ both.1
    | succ i => exact ih i known both.2

/-- An obstruction of the older finite counting lane, not a language
rejection: that lane insists on full coverage for every written where. -/
theorem generic_plain_merges_with_where_cannot_be_forced_through_legacy_counts_coverage518
    {constructors roles} (d : Declaration) (i tag : Nat) (t : PlainTagTree517)
    (written : d.head[i]? = some (authoredPlainTagTree517 tag t))
    (a b : Nat) (ha : a ∈ t.binders) (hb : b ∈ t.binders) (distinct : a ≠ b)
    (cl : Clause) (there : cl ∈ d.requirements) :
    ¬ DeclarationChecked constructors roles d := by
  intro legacy
  have one := if_the_old_coverage_list_passes_each_literal_slot_passes518 _ _ _
    (normalization_preserves_each_literal_pattern_index518 _ _ _ written) (legacy.countsCovered cl there).1
  rw [a_plain_group_with_two_distinct_names_keeps_a_residual_join_in_the_old_counter518 t tag a b ha hb distinct] at one
  contradiction

private theorem counted_pattern_contributes_positive_size518 (p : Pattern) :
    0 < p.encode.size := by
  cases p <;> simp [Pattern.encode,Roles.Term.size] <;> omega

theorem original_nonempty_head_dominates_a_nullary_where_for_every_substitution518
    (a : Pattern) (tail : List Pattern) :
    StableSmaller (a :: tail) [] := by
  intro captures
  constructor
  · change 0 < (normalize (a.subst captures)).encode.size + _
    exact Nat.lt_of_lt_of_le (counted_pattern_contributes_positive_size518 _) (Nat.le_add_right _ _)
  · intro n
    change 0 ≤ _
    exact Nat.zero_le _

theorem original_nonempty_head_also_has_the_unsubstituted_nullary_descent518
    (a : Pattern) (tail : List Pattern) : Smaller (a::tail) [] := by
  constructor
  · change 0 < (normalize a).encode.size + _
    exact Nat.lt_of_lt_of_le (counted_pattern_contributes_positive_size518 _) (Nat.le_add_right _ _)
  · intro n
    change 0 ≤ _
    exact Nat.zero_le _

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
