import Yulang.GeneralDeclarativeI65I74FrameWhereTape507
import Yulang.GeneralDeclarativeI65I74OriginalCorrelationRouting507

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeI65 (AuthoredBodyFrame393 DeepHead DeepHeadMeaning deep_heads_sound frameWhereKids400)
open RetainedFull445 (FullProblem)
open CommonRoleOutermostResolver (All₂)
open SourceSupport502

structure WholeFramePositive507 where
  heads : List G06HeadWire499
  clauses : List WhereTapeEntry507

/-- All of the original head and where-input proofs, at one fixed frame only.
It does not recursively resolve a child or emit an associated output. -/
def findWholeFramePositive507 {s : GeneralDeclarativeI65.State} {q : GeneralDeclarativeI65.Request} (f : AuthoredBodyFrame393 s q) :
    Option WholeFramePositive507 := do
  let hs ← findHeadsAtFixedCapture507 s f.input q.demand.arguments f.decl.head
  let children ← findWholeOriginalWhereTape507 f
  pure ⟨hs,children⟩

theorem whole_positive_result_contains_two_old_checked_witnesses507
    {s : GeneralDeclarativeI65.State} {q : GeneralDeclarativeI65.Request} (f : AuthoredBodyFrame393 s q)
    {result : WholeFramePositive507} (h : findWholeFramePositive507 f = some result) :
    checkG06MixedHeadList499 s f.input q.demand.arguments f.decl.head result.heads = true ∧
      findWholeOriginalWhereTape507 f = some result.clauses := by
  change (Option.bind _ (fun hs => Option.bind _ (fun rows => some (⟨hs,rows⟩ : WholeFramePositive507)))) = _ at h
  obtain ⟨hs,hh,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rows,hr,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨fixed_capture_head_list_replays_in_original_order507 _ _ _ _ hh,hr⟩

theorem whole_positive_at_fixed_frame_is_exactly_old_head_and_all_where_inputs507
    {s : GeneralDeclarativeI65.State} {q : GeneralDeclarativeI65.Request} (f : AuthoredBodyFrame393 s q) :
    (findWholeFramePositive507 f).isSome = true ↔
      All₂ (DeepHead s f.input) q.demand.arguments f.decl.head ∧ wholeFrameWhereInputsHaveOldMeaning507 f := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨head,whereFound⟩ := whole_positive_result_contains_two_old_checked_witnesses507 f hr
    exact ⟨(exact_g06_mixed_head_list_replays_original_argument_and_pattern_order499 ..).mp ⟨r.heads,head⟩,
      (whole_where_tape_is_exact_for_every_ordered_original_clause507 f).mp
        (Option.isSome_iff_exists.mpr ⟨r.clauses,whereFound⟩)⟩
  · rintro ⟨head,whereRead⟩
    obtain ⟨hs,hhs⟩ := Option.isSome_iff_exists.mp ((fixed_capture_heads_exactly_original_deep_heads507 ..).mpr head)
    obtain ⟨rows,hrs⟩ := Option.isSome_iff_exists.mp ((whole_where_tape_is_exact_for_every_ordered_original_clause507 f).mpr whereRead)
    simp [findWholeFramePositive507,hhs,hrs]

/-- The whole-frame result may supply the original per-site positive proof
only if the old three-coordinate binder provenance agrees at that site. -/
theorem whole_fixed_positive_supplies_old_site_after_literal_binder_check507
    {p : FullProblem} (site : G06OriginalSite498 p)
    (whole : (findWholeFramePositive507 site.frame).isSome = true)
    (binder : checkOriginalG06Binder499 site = true) :
    ∃ token, findCorrelationAtOriginalLocation507 p site.frame site.location = some (site,token) := by
  obtain ⟨head,whereRead⟩ :=
    (whole_positive_at_fixed_frame_is_exactly_old_head_and_all_where_inputs507 site.frame).mp whole
  apply exact_old_source_location_and_correlated_read_give_a_real_token507
  exact ⟨(original_g06_binder_check_keeps_all_three_capture_names499 site).mp binder,head,
    whereRead site.clauseIndex site.clause site.child site.clauseAt site.childAt⟩

open GeneralDeclarations (Clause)
open GeneralDeclarativeDemand320 (WhereMeaning)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)

/-- Positive soundness for the head and every real child argument in
one and the same old fitting model, not a claim of child resolution. -/
theorem entire_fixed_positive_frame_has_meaning_in_each_one_old_fit507
    {s : GeneralDeclarativeI65.State} {q : GeneralDeclarativeI65.Request}
    (f : AuthoredBodyFrame393 s q) (whole : (findWholeFramePositive507 f).isSome = true)
    (m : GeneralDeclarativeI65.Model) (fit : GeneralDeclarativeI65.Fits s m) :
    All₂ (DeepHeadMeaning s m f.input) q.demand.arguments f.decl.head ∧
    ∀ (i : Nat) (cl : Clause) (child : GeneralDeclarativeI65.Request),
      f.decl.requirements[i]? = some cl → (frameWhereKids400 f)[i]? = some child →
      All₂ (WhereMeaning (authoredRegistry s.current).constructors
        (interpretation s.current.environment.source.snapshot) f.names.input m.assignment)
        child.demand.arguments cl.arguments := by
  obtain ⟨head,whereRead⟩ := (whole_positive_at_fixed_frame_is_exactly_old_head_and_all_where_inputs507 f).mp whole
  exact ⟨deep_heads_sound head m fit,fun i cl child atCl atChild =>
    GeneralDeclarativeDemand320.where_args (whereRead i cl child atCl atChild) m.assignment fit.1.1⟩

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
