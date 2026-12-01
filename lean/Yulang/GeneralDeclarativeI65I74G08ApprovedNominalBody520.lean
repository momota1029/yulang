import Yulang.GeneralDeclarativeI65I74G08ApprovedNominalSeparation520
import Yulang.GeneralDeclarativeI65I74G08PlainRootWhereReport518

set_option maxHeartbeats 35000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open GeneralDeclarations (Checked)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeI65 (WrittenJoinEvent381)
open GeneralDeclarativeWitnessTree349 (dictionaryTree)
open ResidualScope508 (ActualEventCell509 ReadActualEvents509 ForestCode509 BuiltForest509
  OriginalForestAddressed509 readActualJoinedEvent510 appendExactRows509 exactForestWrites508)

def approvedEventLiteralBody520 {p : FullProblem} {q : I72.Request}
    (actual : ActualEventCell509 p q) : LiteralG08Body518 p.old.state q :=
  ⟨actual.1.frame,actual.2.node.checked.identified,actual.1.outputs⟩

theorem a_previously_selected_nominal_event_keeps_the_unmodified_literal_old_write_stream520
    {p : FullProblem} {q : I72.Request} (actual : ActualEventCell509 p q) :
    (approvedEventLiteralBody520 actual).kids = actual.1.kids ∧
    (approvedEventLiteralBody520 actual).writes = Check408.encodedEventWrites actual.1 := by
  exact ⟨rfl,literal_frame_writes_are_the_unmodified_legacy_B6_encoding_when_given_the_same_body518
    actual.1 actual.2.node.checked⟩

/-- Explicit entry solely for an independently approved, already
selected nominal event. It is never a fallback from a failed open
signed check and never builds a fresh mixed nominal selection. -/
def checkApprovedNominalLiteralReport520 {p : FullProblem} (e : WrittenJoinEvent381 p.old.state.core)
    (same : e.request = p.old.root) (checked : Checked (authoredRegistry p.old.state.core.current))
    (witness : NominalWholeWitness517) (readChildren : ReadActualEvents509 p)
    (report : Checker408.Result) (forest : ForestCode509) : Bool :=
  match readApprovedNominalWhole517 (p:=p) e checked witness with
  | none => false
  | some old =>
    checkPlainRootWithOriginalWhere518 readChildren
      (approvedEventLiteralBody520 (same ▸ old : ActualEventCell509 p p.old.root)) report forest

theorem replay_of_an_approved_nominal_report_is_exactly_its_original_event_and_complete_where_forest520
    {p : FullProblem} (e : WrittenJoinEvent381 p.old.state.core)
    (same : e.request = p.old.root) (checked : Checked (authoredRegistry p.old.state.core.current))
    (witness : NominalWholeWitness517) (readChildren : ReadActualEvents509 p)
    (report : Checker408.Result) :
    (∃ forest, checkApprovedNominalLiteralReport520 e same checked witness readChildren report forest = true) ↔
    ∃ old : ActualEventCell509 p e.request,
      readApprovedNominalWhole517 e checked witness = some old ∧
      ExactPlainRootWithOriginalWhere518 readChildren
        (approvedEventLiteralBody520 (same ▸ old : ActualEventCell509 p p.old.root)) report := by
  constructor
  · rintro ⟨forest,yes⟩
    cases h : readApprovedNominalWhole517 (p:=p) e checked witness with
    | none => simp [checkApprovedNominalLiteralReport520,h] at yes
    | some old =>
      refine ⟨old,rfl,(plain_root_and_legacy_kids_have_a_numeric_where_witness_iff_the_exact_original_report518
        readChildren _ report).mp ⟨forest,?_⟩⟩
      simpa [checkApprovedNominalLiteralReport520,h] using yes
  · rintro ⟨old,h,exact⟩
    obtain ⟨f,got⟩ :=
      (plain_root_and_legacy_kids_have_a_numeric_where_witness_iff_the_exact_original_report518
        readChildren _ report).mpr exact
    exact ⟨f,by simpa [checkApprovedNominalLiteralReport520,h] using got⟩

theorem the_approved_nominal_body_preserves_the_actual_legacy_dictionary_and_prewriting_authored_origin520
    {p : FullProblem} (e : WrittenJoinEvent381 p.old.state.core)
    (same : e.request = p.old.root) (checked : Checked (authoredRegistry p.old.state.core.current))
    (witness : NominalWholeWitness517) (readChildren : ReadActualEvents509 p)
    (report : Checker408.Result) (forest : ForestCode509)
    (accepted : checkApprovedNominalLiteralReport520 e same checked witness readChildren report forest = true) :
    ∃ (old : ActualEventCell509 p e.request)
        (kids : BuiltForest509 p
          (approvedEventLiteralBody520 (same ▸ old : ActualEventCell509 p p.old.root)).kids),
      readActualJoinedEvent510 e checked = some old ∧
      witness.centers = approvedOriginalJoinedCenters517 e ∧
      OriginalForestAddressed509 readChildren kids.2 ∧
      report.tree = dictionaryTree (literalPlainRootDictionary518
        (approvedEventLiteralBody520 (same ▸ old : ActualEventCell509 p p.old.root)) kids) ∧
      report.writes = Check408.encodedEventWrites
        (same ▸ old : ActualEventCell509 p p.old.root).1 ++ exactForestWrites508 kids.2 ∧
      ∀ model : I72.Model,
        FitsFull (appendExactRows509 p (literalPlainRootRows518
          (approvedEventLiteralBody520 (same ▸ old : ActualEventCell509 p p.old.root)) kids)).state model →
        FitsFull p.state model ∧
        ∀ row ∈ literalPlainRootRows518
          (approvedEventLiteralBody520 (same ▸ old : ActualEventCell509 p p.old.root)) kids, row.Means model := by
  obtain ⟨old,h,_,kids,visible,tree,_verdict,writes⟩ :=
    (replay_of_an_approved_nominal_report_is_exactly_its_original_event_and_complete_where_forest520
      e same checked witness readChildren report).mp ⟨forest,accepted⟩
  obtain ⟨before,_,_,centers,_⟩ :=
    the_nominal_lane_does_not_change_the_old_joined_event_or_accept_a_split_center517
      e checked witness old h
  refine ⟨old,kids,before,centers,visible,tree,?_,?_⟩
  · simpa [literalPlainRootWrites518,
      (a_previously_selected_nominal_event_keeps_the_unmodified_literal_old_write_stream520
        (same ▸ old : ActualEventCell509 p p.old.root)).2] using writes
  · exact every_original_write_of_this_plain_root_report_means_its_same_target_in_all_postfits518 _ kids

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
