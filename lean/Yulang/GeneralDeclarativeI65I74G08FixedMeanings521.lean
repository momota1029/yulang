import Yulang.GeneralDeclarativeI65I74G08FixedGoal521

set_option maxHeartbeats 26000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarativeOrigins321 (restriction backed_iff)
open GeneralDeclarativeHead320 (Equation byMode)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeWitnessDeclaredState357 (observed)
open GeneralNominalMaterialization (Mode)
open PlainMerged416 (variantRow416)
open ResidualScope508 (BuiltForest509)

private theorem an_independent_source_row_was_already_an_actual_old_equation521
    {p : FullProblem} (s : SourceLedger502 p) {e : Equation}
    (seen : e ∈ (restriction s.backed).equations) :
    e ∈ p.old.state.core.current.ordinary.equations := by
  obtain ⟨_,source,_⟩ := (backed_iff s.backed _).mp seen
  exact s.backed.ordinary source

theorem the_fixed_plain_meaning_holds_at_every_original_coordinate_in_every_old_fit521
    {p : FullProblem} {s : SourceLedger502 p} {r : G08PlainReport521}
    (j : G08PlainSource521 p s r) (m : I72.Model) (fit : Fits p.old.state m) :
    G08PlainMeaning521 j m := by
  constructor
  · intro mode
    cases mode
    · exact fit.1.1.2 _ (an_independent_source_row_was_already_an_actual_old_equation521 s j.lower)
    · exact fit.1.1.2 _ (an_independent_source_row_was_already_an_actual_old_equation521 s j.upper)
    · exact fit.1.1.2 _ j.center
  · intro binder capture got
    rw [j.copies] at got
    change (binder,capture) ∈ (j.written.binders.map (fun b => (b,j.whole))).map
      (fun e => (e.1,literalWholeCaptureWord517 e.2)) at got
    rw [List.map_map] at got
    obtain ⟨b,_,pair⟩ := List.mem_map.mp got
    exact (congrArg Prod.snd pair).symm

theorem the_fixed_nominal_meaning_uses_only_the_original_authored_view_in_every_old_fit521
    {p : FullProblem} {r : G08NominalReport521}
    (j : G08NominalSource521 p r) (m : I72.Model) (fit : Fits p.old.state m) :
    G08NominalMeaning521 j m := by
  have seen : ∀ mode : Mode,
      observed (byMode j.arg mode) r.tag r.name (byMode j.whole mode)
        ∈ p.old.state.core.current.visible := by
    intro mode
    cases mode
    · exact j.lower
    · exact j.upper
    · exact j.center
  constructor
  · intro mode
    exact fit.1.2 _ (seen mode)
  · intro b center atB
    rw [j.copies] at atB
    simp only [List.mem_cons,List.not_mem_nil,or_false] at atB
    exact atB.elim (fun x => congrArg Prod.snd x)
      (fun x => congrArg Prod.snd x)

theorem the_given_original_body_and_actual_where_forest_keep_every_original_output_ordinal_and_postfit521
    {p : FullProblem} (b : LiteralG08Body518 p.old.state p.old.root)
    (forest : BuiltForest509 p b.kids) :
    G08LiteralAttachment521 b.frame b forest := by
  exact ⟨rfl,fun i => (plain_body_rows_at_each_index_have_exact_original_occurrence_and_literal_target518 b i).2,
    every_original_write_of_this_plain_root_report_means_its_same_target_in_all_postfits518 b forest⟩

theorem every_fixed_plain_attachment_keeps_its_whole_named_inputs_and_the_original_where_and_B6_stream521
    {p : FullProblem} {s : SourceLedger502 p} {r : G08PlainReport521}
    (j : G08PlainSource521 p s r) (b : LiteralG08Body518 p.old.state p.old.root)
    (atBody : G08PlainAttached521 j b.frame) (forest : BuiltForest509 p b.kids) :
    G08LiteralAttachment521 b.frame b forest ∧
    ∀ binder word, (binder,word) ∈ r.localReport.copies → literalWholeCaptureWord517 (b.frame.input binder) = word := by
  refine ⟨the_given_original_body_and_actual_where_forest_keep_every_original_output_ordinal_and_postfit521 b forest,?_⟩
  intro binder word came
  rw [j.copies] at came
  change (binder,word) ∈ (j.written.binders.map (fun b => (b,j.whole))).map
    (fun e => (e.1,literalWholeCaptureWord517 e.2)) at came
  rw [List.map_map] at came
  obtain ⟨bname,member,pair⟩ := List.mem_map.mp came
  have same : bname = binder := congrArg Prod.fst pair
  subst bname
  exact (congrArg literalWholeCaptureWord517 (atBody.2.2 _ member)).trans (congrArg Prod.snd pair)

theorem every_fixed_nominal_attachment_keeps_its_original_B6_stream_without_overwriting_its_prepared_ends521
    {p : FullProblem} {r : G08NominalReport521}
    (j : G08NominalSource521 p r) (b : LiteralG08Body518 p.old.state p.old.root)
    (atBody : G08NominalAttached521 j b.frame) (forest : BuiltForest509 p b.kids) :
    G08LiteralAttachment521 b.frame b forest ∧
    ∀ binder center, (binder,center) ∈ r.centers → (b.frame.input binder).center = center :=
  ⟨the_given_original_body_and_actual_where_forest_keep_every_original_output_ordinal_and_postfit521 b forest,atBody.2.2⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
