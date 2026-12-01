import Yulang.GeneralDeclarativeI65I74G08PlainOnlyReport518

set_option maxHeartbeats 26000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open ResidualScope508 (ForestCode509 ReadActualEvents509 BuiltForest509 OriginalForestAddressed509
  appendExactRows509)
open GeneralDeclarativeWitnessTree349 (dictionaryTree)

theorem relative_full_plain_report_reifies_iff_the_elected_body_and_exact_where_report518
    {p : FullProblem} (s : SourceLedger502 p)
    (read : OriginalCandidateReader518 p (PlainSourceRows518 s)) (children : ReadActualEvents509 p)
    (r : Checker408.Result) :
    (∃ w, checkPlainOnlyRootReport518 s read children r w = true) ↔
    ∃ chosen : SelectedG08Cell518 p (PlainSourceRows518 s), ∃ body : LiteralG08Body518 p.old.state p.old.root,
      readPlainOnlyElectedBody518 s read = some (chosen,body) ∧
        ExactPlainRootWithOriginalWhere518 children body r := by
  constructor
  · rintro ⟨w,run⟩
    cases chosen : readPlainOnlyElectedBody518 s read with
    | none => simp [checkPlainOnlyRootReport518,chosen] at run
    | some pair =>
      obtain ⟨got,body⟩ := pair
      exact ⟨got,body,rfl,(plain_root_and_legacy_kids_have_a_numeric_where_witness_iff_the_exact_original_report518
        children body r).mp ⟨w,by simpa [checkPlainOnlyRootReport518,chosen] using run⟩⟩
  · rintro ⟨chosen,body,elected,exact⟩
    obtain ⟨w,run⟩ := (plain_root_and_legacy_kids_have_a_numeric_where_witness_iff_the_exact_original_report518
      children body r).mpr exact
    exact ⟨w,by simp [checkPlainOnlyRootReport518,elected,run]⟩

theorem the_same_actual_plain_report_has_all_head_arguments_and_unchanged_output_targets_in_all_postfits518
    {p : FullProblem} (s : SourceLedger502 p)
    (read : OriginalCandidateReader518 p (PlainSourceRows518 s)) (children : ReadActualEvents509 p)
    (r : Checker408.Result) (wire : ForestCode509) (run : checkPlainOnlyRootReport518 s read children r wire = true) :
    ∃ (c : SelectedG08Cell518 p (PlainSourceRows518 s)) (b : LiteralG08Body518 p.old.state p.old.root)
      (kids : BuiltForest509 p b.kids),
      readPlainOnlyElectedBody518 s read = some (c,b) ∧ OriginalForestAddressed509 children kids.2 ∧
      r.tree = dictionaryTree (literalPlainRootDictionary518 b kids) ∧
      r.verdict = .selected (literalPlainRootDictionary518 b kids) ∧ r.writes = literalPlainRootWrites518 b kids ∧
      ∀ m : I72.Model, FitsFull (appendExactRows509 p (literalPlainRootRows518 b kids)).state m →
        FitsFull p.state m ∧
        (∀ j : Fin p.old.root.demand.arguments.length, PlainArgumentModelEvidence518 b.frame m j.val) ∧
        (∀ row ∈ literalPlainRootRows518 b kids, row.Means m) := by
  obtain ⟨c,b,elected,_,kids,whereAt,tree,verdict,writes⟩ :=
    (relative_full_plain_report_reifies_iff_the_elected_body_and_exact_where_report518 s read children r).mp ⟨wire,run⟩
  obtain ⟨_,a,_,frame⟩ :=
    explicit_plain_only_body_elects_a_single_actual_source_candidate_after_every_visit518 s read c b elected
  refine ⟨c,b,kids,elected,whereAt,tree,verdict,writes,?_⟩
  intro m fits
  have old := every_original_write_of_this_plain_root_report_means_its_same_target_in_all_postfits518 b kids m fits
  exact ⟨old.1, frame.symm ▸ all_arguments_of_the_admitted_plain_candidate_have_original_head_meaning_together518
    a.completeHead m old.1.1,old.2⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
