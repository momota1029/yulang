import Yulang.GeneralDeclarativeI65I74G21FixedWitnessCapacity545
import Yulang.GeneralDeclarativeI65I74G21ExecutableFixedEffectCounterfit545

namespace Yulang.G21OriginalKind535.FixedEffect545
open Common (Occurrence rowLe)

def anchorTaut : Term × Term := (.empty,.empty)
def JointFailures (table : List (List Occurrence)) (c qs : Constraints) : Prop :=
  ∃ r, fits c r (supportRows table) ∧
    ∀ q ∈ qs, ¬ rowLe (q.1.rows r (supportRows table)) (q.2.rows r (supportRows table))

def FitsPoints (table : List (List Occurrence)) (c qs : Constraints) (x : Occurrence → Bits) : Prop :=
  (∀ o ∈ finiteWitnessPool table qs.length, passes c (x o) (supportBits table o) = true) ∧
  ∀ q ∈ qs, ∃ o ∈ finiteWitnessPool table qs.length, claim (x o) (supportBits table o) q = false

theorem a_failed_row_inclusion_has_a_failing_actual_occurrence {a b : Common.Row}
    (h : ¬ rowLe a b) : ∃ o, a o ∧ ¬ b o := by
  classical
  by_cases bad : ∃ o, a o ∧ ¬b o
  · exact bad
  · exact False.elim (h (fun o yes => Classical.byContradiction (fun no => bad ⟨o,yes,no⟩)))

theorem claim_false_exactly_means_actual_membership_on_the_source_but_not_the_target
    {fixed free : Rows} {o : Occurrence} {x y : Bits}
    (fx : Matches free o x) (fy : Matches fixed o y) (q : Term × Term) :
    claim x y q = false ↔ q.1.rows free fixed o ∧ ¬ q.2.rows free fixed o := by
  rw [Bool.eq_false_iff]
  change (¬ claim x y q = true) ↔ _
  rw [not_congr (claim_iff x y q),term_point_semantics fx fy,term_point_semantics fx fy]
  classical
  exact not_imp

theorem joint_failures_are_exactly_one_global_row_fit_and_compatible_bounded_witnesses
    (table : List (List Occurrence)) (c qs : Constraints) :
    JointFailures table c qs ↔ feasible (supportedProfiles table) c anchorTaut = true ∧
       ∃ x, FitsPoints table c qs x := by
  classical
  let f := supportRows table
  constructor
  · rintro ⟨r,fit,bad⟩
    have whole : feasible (supportedProfiles table) c anchorTaut = true :=
      (feasible_iff_exists_actual_rows (actual_finite_anchor_support_certifies_coverage_and_realizability table)).mpr ⟨r,fit⟩
    let pick (q : {q // q ∈ qs}) : Occurrence :=
      Classical.choose (a_failed_row_inclusion_has_a_failing_actual_occurrence (bad q.val q.property))
    have hp (q : {q // q ∈ qs}) :
        q.val.1.rows r f (pick q) ∧ ¬ q.val.2.rows r f (pick q) :=
      Classical.choose_spec (a_failed_row_inclusion_has_a_failing_actual_occurrence (bad q.val q.property))
    let selected := qs.attach.map pick
    have cap : selected.length ≤ qs.length := by simp [selected]
    let home := remapWitness table selected
    let inverse (o : Occurrence) := selected.find? (fun w => decide (home w = o))
    let bits (o : Occurrence) := (inverse o).elim (baselineBits table c anchorTaut o) (actualFlags r)
    have okay (o : Occurrence) : passes c (bits o) (supportBits table o) = true := by
      unfold bits
      cases inv : inverse o with
      | none => exact baseline_fits_at_every_actual_occurrence whole o
      | some w =>
        have original : w ∈ selected := List.mem_of_find?_eq_some inv
        have same : home w = o := of_decide_eq_true (List.find?_some (p := fun w => decide (home w = o)) inv)
        have eq := (every_selected_occurrence_moves_into_the_bounded_pool_with_its_actual_profile
          table selected qs.length cap w original).2
        change supportBits table (home w) = supportBits table w at eq
        rw [same] at eq
        have ok := (local_passes_iff (c := c) (actual_flags_match r w) (support_bits_match table w)).mpr
          (fun e h => fit e h w)
        change passes c (actualFlags r w) (supportBits table o) = true
        rw [eq]
        exact ok
    have retrieves (o : Occurrence) (inChosen : o ∈ selected) : inverse (home o) = some o := by
      cases inv : inverse (home o) with
      | none =>
        exact False.elim (List.find?_eq_none.mp inv o inChosen (by simp))
      | some w =>
        have original := List.mem_of_find?_eq_some inv
        have eq : home w = home o := of_decide_eq_true
          (List.find?_some (p := fun w => decide (home w = home o)) inv)
        have e := remapping_preserves_distinct_witnesses_even_when_their_outside_profiles_agree
          table selected original inChosen eq
        subst w
        rfl
    refine ⟨whole,bits,fun o _ => okay o,?_⟩
    intro q hq
    let tagged : {q // q ∈ qs} := ⟨q,hq⟩
    let w := pick tagged
    have chosen : w ∈ selected := List.mem_map_of_mem (by simp [tagged])
    obtain ⟨inPool,preserve⟩ := every_selected_occurrence_moves_into_the_bounded_pool_with_its_actual_profile
      table selected qs.length cap w chosen
    refine ⟨home w,inPool,?_⟩
    change claim ((inverse (home w)).elim _ _) (supportBits table (home w)) q = false
    rw [retrieves w chosen]
    change supportBits table (home w) = supportBits table w at preserve
    rw [preserve]
    exact (claim_false_exactly_means_actual_membership_on_the_source_but_not_the_target
      (actual_flags_match r w) (support_bits_match table w) q).mpr (hp tagged)
  · rintro ⟨whole,bits,atPool,tested⟩
    let chosen (o : Occurrence) : Bits :=
      if o ∈ finiteWitnessPool table qs.length then bits o else baselineBits table c anchorTaut o
    let r : Rows := fun n o => chosen o n = true
    have mat (o : Occurrence) : Matches r o (chosen o) := fun _ => Iff.rfl
    have okay (o : Occurrence) : passes c (chosen o) (supportBits table o) = true := by
      by_cases yes : o ∈ finiteWitnessPool table qs.length
      · simpa [chosen,yes] using atPool o yes
      · simpa [chosen,yes] using baseline_fits_at_every_actual_occurrence whole o
    refine ⟨r,fun e he o => (local_passes_iff (mat o) (support_bits_match table o)).mp (okay o) e he,?_⟩
    intro q hq all
    obtain ⟨o,ho,neg⟩ := tested q hq
    have real : claim (chosen o) (supportBits table o) q = false := by simpa [chosen,ho] using neg
    obtain ⟨left,right⟩ := (claim_false_exactly_means_actual_membership_on_the_source_but_not_the_target
      (mat o) (support_bits_match table o) q).mp real
    exact right (all o left)

end Yulang.G21OriginalKind535.FixedEffect545
