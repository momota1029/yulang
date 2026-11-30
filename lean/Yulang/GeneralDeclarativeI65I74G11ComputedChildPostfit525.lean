import Yulang.GeneralDeclarativeI65I74G11ComputedChildReport525

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open MergedAmbiguity522 (G09OriginalReader522)
open OriginalElection524
open CandidateTape485
open ResidualScope508

theorem computed_parent_and_child_outputs_apply_only_the_exact_reported_equalities525
    {p : FullProblem} {s : SourceLedger502 p} {read : G09OriginalReader522 s}
    {gate : Option PreElection485} {frames : List (PhysicalOriginalFrame509 p)} {r : Checker408.Result}
    (h : ExactComputedWhereExplicit525 read gate frames r) :
    ∃ (chosen : Seat524) (f : ElectedExplicitFrame525 read chosen),
      let children := originalChildSourceProblem525 frames
      let enriched := enrichFullProblem525 children (sourceExplicitAtlas525 f.source.frame)
      ∃ rows : List (RetainedEquation enriched.old.state),
        ExactG10Winner524 read gate chosen ∧
        rows.map decodeRowWrite509 = r.writes ∧
        ∀ m : I72.Model, FitsFull (appendExactRows509 enriched rows).state m ↔
          FitsFull p.state m ∧ ∀ w ∈ r.writes, PhysicalWriteMeans525 m w := by
  obtain ⟨_,_,_,chosen,f,writes,kids,elect,source,_,rfl⟩ := h
  let children := originalChildSourceProblem525 frames
  let atlas := sourceExplicitAtlas525 f.source.frame
  let enriched := enrichFullProblem525 children atlas
  obtain ⟨parent,_,parentWrites,_⟩ := compiled_source_has_exact_retained_rows_without_overwriting_any_previous_constraint525
    children f.source.frame f.source.ready.identified writes source
  let head : List (RetainedEquation enriched.old.state) := parent
  let tail : List (RetainedEquation enriched.old.state) :=
    (originalForestRows509 kids.2).map (embedRetainedBeforeEnrichment525 (s := children.old.state) atlas)
  let full : List (RetainedEquation enriched.old.state) := head ++ tail
  have tailExact : tail.map decodeRowWrite509 = exactForestWrites508 kids.2 := by
    change List.map decodeRowWrite509 (List.map (embedRetainedBeforeEnrichment525 (s := children.old.state) atlas) _) = _
    rw [List.map_map,←physical_forest_rows_reencode_the_exact_preorder_writes509]
    rfl
  have report : full.map decodeRowWrite509 = (resultWithComputedWhere525 f frames writes kids).writes := by
    change List.map decodeRowWrite509 (head ++ tail) = writes ++ exactForestWrites508 kids.2
    rw [List.map_append,tailExact]
    exact congrArg (· ++ exactForestWrites508 kids.2) parentWrites
  refine ⟨chosen,f,full,elect,report,?_⟩
  intro m
  rw [←report,append_enriched_exact_rows_is_equivalent_to_old_fits_and_their_original_encoded_equalities525,
    show FitsFull children.state m ↔ FitsFull p.state m from
      making_typed_output_annotations_available_does_not_change_any_fitting_model525 p (sourceAtlasFromOriginalFrames525 frames) m]

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525
