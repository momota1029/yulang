import Yulang.GeneralDeclarativeI65I74G21OriginalCaptureEvidenceFrame548
import Init.Omega

namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State Model)

theorem the_two_effect_rows_of_a_fixed_original_capture_are_uniquely_determined
    (k : CapturedArrow) (seed : AuthoredAssignment541) (f g : Rows)
    (hf : k.assigns seed f) (hg : k.assigns seed g) :
    f 0 = g 0 ∧ f 1 = g 1 := by
  have eq := hf.symm.trans hg
  have fields := CommonNominalSyntax.Layer.arrow.inj eq
  exact ⟨fields.2.1,fields.2.2.2⟩

theorem every_allocated_effect_slot_has_a_unique_actual_predicate
    (seed : AuthoredAssignment541) (ks : List CapturedArrow) (off i : Nat) (f g : Rows)
    (hf : knownCapturedEffects seed f off ks) (hg : knownCapturedEffects seed g off ks)
    (inside : i < 2 * ks.length) : f (off+i) = g (off+i) := by
  induction ks generalizing off i with
  | nil => simp at inside
  | cons k rest ih =>
    have both := the_two_effect_rows_of_a_fixed_original_capture_are_uniquely_determined k seed
      (fun n => f (off+n)) (fun n => g (off+n)) hf.1 hg.1
    cases i with
    | zero => exact both.1
    | succ n =>
      cases n with
      | zero => exact both.2
      | succ n =>
        have bound : n < 2 * rest.length := by simp only [List.length_cons] at inside; omega
        have z := ih (off+2) n hf.2 hg.2 bound
        change f (off+(n+2)) = g (off+(n+2))
        rw [Nat.add_comm n 2,← Nat.add_assoc]
        exact z

theorem preparation_chooses_the_same_capture_list_regardless_of_finite_evidence
    {s : State} {seed : Model} (p q : PreparedLocalCaptureFrame s seed) :
    p.captures = q.captures :=
  congrArg Prod.fst (Option.some.inj (p.sourceReads.symm.trans q.sourceReads))

theorem one_prepared_table_has_exactly_the_required_slot_count
    {s : State} {seed : Model} (p : PreparedLocalCaptureFrame s seed) :
    p.table.length = 2*p.captures.length := by
  have h := congrArg List.length p.evidenceMatches
  simp only [List.length_map] at h
  rw [PreparedLocalCaptureFrame.table,every_local_capture_uses_two_distinct_slots_even_if_its_name_repeats,h]

theorem two_certified_tables_may_be_different_lists_but_have_identical_actual_effect_predicates
    {s : State} {seed : Model} (p q : PreparedLocalCaptureFrame s seed) :
    supportRows p.table = supportRows q.table := by
  have same := preparation_chooses_the_same_capture_list_regardless_of_finite_evidence p q
  have proofQ := prepared_source_evidence_certifies_all_its_absolute_effect_slots q
  rw [← same] at proofQ
  funext i
  by_cases h : i < 2*p.captures.length
  · have checked := every_allocated_effect_slot_has_a_unique_actual_predicate seed.assignment p.captures 0 i
      (supportRows p.table) (supportRows q.table)
      (prepared_source_evidence_certifies_all_its_absolute_effect_slots p) proofQ h
    simpa only [Nat.zero_add] using checked
  · have hp : p.table.length ≤ i := by
      rw [one_prepared_table_has_exactly_the_required_slot_count]
      exact Nat.le_of_not_gt h
    have hq : q.table.length ≤ i := by
      rw [one_prepared_table_has_exactly_the_required_slot_count,← same]
      exact Nat.le_of_not_gt h
    have plook : p.table[i]? = none := List.getElem?_eq_none hp
    have qlook : q.table[i]? = none := List.getElem?_eq_none hq
    change (fun o : Common.Occurrence => o ∈ p.table[i]?.getD []) =
      (fun o : Common.Occurrence => o ∈ q.table[i]?.getD [])
    rw [plook,qlook]

end Yulang.G21OriginalKind535.FixedEffect545
