import Yulang.GeneralDeclarativeI65I74ProjectedReadinessChange496
import Yulang.GeneralDeclarativeI65I74OriginalWhereMeaning496

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeOrigins321 (restriction)
open GeneralDeclarativeLowerKnown321 (Ready Knows knows_row knows_mono)
open GeneralDeclarativeWitnessOrigins350 (Table Attached support visible_iff)
open RetainedFull445 (FullProblem)

theorem fitting_original_int_field_excludes_every_projected_scalar_mismatch496
    {p : FullProblem} {a : RawWhereSpan494} {t : Table}
    (atTable : Attached p.old.state.core.current.ordinary t)
    (raw : OriginalWhereSpan496 p.old a) (m : I72.Model) (fit : Fits p.old.state m) :
    ¬originalWhereHasFieldConflict496 atTable a := by
  rintro ⟨base,different,knows⟩
  have rawInt : Knows p.old.state.core.current.ordinary a.field.center (.primitive (.scalar .int) 0) :=
    knows_row (code := .primitive (.scalar .int) []) (raw.2.2.2.2 .actual).2.2 rfl
  have inModel := actual_known_scalar_is_seen_in_every_fit494 rawInt m.assignment fit.1.1
  exact different_known_scalar_cannot_be_the_int_field494 (support atTable) different knows
    m.assignment fit.1.1 inModel.1

theorem adding_visible_rows_transports_original_preparation496 {p : FullProblem}
    {a : RawWhereSpan494} {c : RawTailCandidateClaim493} {old now : Table}
    (left : Attached p.old.state.core.current.ordinary old)
    (right : Attached p.old.state.core.current.ordinary now)
    (includeRows : GeneralDeclarativeWitnessOrigins350.visible old ⊆
      GeneralDeclarativeWitnessOrigins350.visible now)
    (m : I72.Model) (fit : Fits p.old.state m)
    (prior : originalPreparedWhere496 left a c) :
    originalPreparedWhere496 right a c := by
  obtain ⟨safe,loc,_,raw,int⟩ := prior
  refine ⟨safe,loc,fitting_original_int_field_excludes_every_projected_scalar_mismatch496
    right raw m fit,raw,?_⟩
  apply knows_mono (s := restriction (support left)) (t := restriction (support right)) rfl _ int
  intro row h
  exact (visible_iff right _).mpr (includeRows ((visible_iff left _).mp h))

theorem an_original_ready_report_is_stable_under_extra_visible_rows496 {p : FullProblem}
    {a : RawWhereSpan494} {c : RawTailCandidateClaim493} {old now : Table} {site : OriginalWhereDigest496}
    (left : Attached p.old.state.core.current.ordinary old)
    (right : Attached p.old.state.core.current.ordinary now)
    (includeRows : GeneralDeclarativeWitnessOrigins350.visible old ⊆
      GeneralDeclarativeWitnessOrigins350.visible now)
    (m : I72.Model) (fit : Fits p.old.state m)
    (prior : checkOriginalWhereReport496 p a c old (.lowerReady site) = true) :
    checkOriginalWhereReport496 p a c now (.lowerReady site) = true := by
  obtain ⟨before,read,eq⟩ := (check_original_where_report_exact496 left a c _).mp prior
  have hasCtor := (checked_projected_lower_matches_where_readiness496 left a).mpr read
  have retained := projected_constructor_survives_more_visible_support496 left right includeRows _ hasCtor
  exact (check_original_where_report_exact496 right a c _).mpr
    ⟨adding_visible_rows_transports_original_preparation496 left right includeRows m fit before,
      (checked_projected_lower_matches_where_readiness496 right a).mp retained,eq⟩

theorem an_original_delayed_report_can_only_delay_or_read_at_the_same_site_after_release496 {p : FullProblem}
    {a : RawWhereSpan494} {c : RawTailCandidateClaim493} {old now : Table} {site : OriginalWhereDigest496}
    (left : Attached p.old.state.core.current.ordinary old)
    (right : Attached p.old.state.core.current.ordinary now)
    (includeRows : GeneralDeclarativeWitnessOrigins350.visible old ⊆
      GeneralDeclarativeWitnessOrigins350.visible now)
    (m : I72.Model) (fit : Fits p.old.state m)
    (prior : checkOriginalWhereReport496 p a c old (.lowerDelayed site) = true) :
    checkOriginalWhereReport496 p a c now (.lowerDelayed site) = true ∨
    (checkOriginalWhereReport496 p a c now (.lowerReady site) = true ∧
      ∃ tag, ProjectedConstructorChange496 (old := old) right a.tail.lower tag) := by
  obtain ⟨before,wait,same⟩ := (check_original_where_report_exact496 left a c _).mp prior
  have prepared := adding_visible_rows_transports_original_preparation496 left right includeRows m fit before
  cases test : checkProjectedConstructor496 p.old.state.core.current.ordinary now a.tail.lower
  · exact .inl ((check_original_where_report_exact496 right a c _).mpr
      ⟨prepared,(checked_projected_lower_matches_where_delay496 right a).mp test,same⟩)
  · have wasUnknown := (checked_projected_lower_matches_where_delay496 left a).mpr wait
    exact .inr ⟨(check_original_where_report_exact496 right a c _).mpr
      ⟨prepared,(checked_projected_lower_matches_where_readiness496 right a).mp test,same⟩,
      a_false_to_true_lower_read_has_a_new_constructor_or_alias496 left right _ wasUnknown test⟩

theorem projected_scalar_check_ignores_visibility_encoding496 {s : GeneralDeclarativeHead320.State}
    {old now : Table} (left : Attached s old) (right : Attached s now)
    (same : ∀ row, row ∈ GeneralDeclarativeWitnessOrigins350.visible old ↔
      row ∈ GeneralDeclarativeWitnessOrigins350.visible now)
    (site : Nat) (criterion : Inference.Base → Bool) :
    checkProjectedScalar496 s old site criterion = checkProjectedScalar496 s now site criterion := by
  have mono {a b : Table} (x : Attached s a) (y : Attached s b)
      (sub : GeneralDeclarativeWitnessOrigins350.visible a ⊆ GeneralDeclarativeWitnessOrigins350.visible b)
      (yes : checkProjectedScalar496 s a site criterion = true) :
      checkProjectedScalar496 s b site criterion = true := by
    obtain ⟨tag,passed,h⟩ := (check_projected_scalar_exact496 x _ _).mp yes
    apply (check_projected_scalar_exact496 y _ _).mpr
    refine ⟨tag,passed,knows_mono (s := restriction (support x)) (t := restriction (support y)) rfl ?_ h⟩
    intro row here
    exact (visible_iff y _).mpr (sub ((visible_iff x _).mp here))
  exact Bool.eq_iff_iff.mpr
    ⟨mono left right (fun row x => (same row).mp x),mono right left (fun row x => (same row).mpr x)⟩

theorem original_where_report_ignores_visibility_encoding496 {p : FullProblem}
    (a : RawWhereSpan494) (c : RawTailCandidateClaim493) {old now : Table}
    (left : Attached p.old.state.core.current.ordinary old)
    (right : Attached p.old.state.core.current.ordinary now)
    (same : ∀ row, row ∈ GeneralDeclarativeWitnessOrigins350.visible old ↔
      row ∈ GeneralDeclarativeWitnessOrigins350.visible now) :
    originalWhereReport496 p a c old = originalWhereReport496 p a c now := by
  rw [originalWhereReport496,originalWhereReport496]
  unfold checkBackedScalarConflict496 checkBackedScalarInt496
  rw [projected_scalar_check_ignores_visibility_encoding496 left right same,
    projected_scalar_check_ignores_visibility_encoding496 left right same,
    projected_constructor_ignores_visibility_encoding496 left right same]

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
