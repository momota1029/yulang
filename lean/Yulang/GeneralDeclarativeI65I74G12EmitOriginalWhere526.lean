import Yulang.GeneralDeclarativeI65I74G12ExactElectedFrame526

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalDefault526

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open MergedAmbiguity522 (G09OriginalReader522 checkDistinctActualSiblingRequests523)
open OriginalElection524
open CandidateTape485
open ResidualScope508
open GeneralDeclarativeI65 (frameWhereKids400)
open GeneralDeclarativeWitnessTree349 (dictionaryTree)
open CommonRoleOutermostResolver (Dictionary)

def originalAuthoredResult526 {p : FullProblem} {s : SourceLedger502 p} {read : G09OriginalReader522 s}
    {chosen : Seat524} (f : SelectedOutputFrame526 read chosen)
    (frames : List (PhysicalOriginalFrame509 p)) (writes : List Check408.Write)
    (kids : BuiltForest509 (originalWhereSource526 frames) (frameWhereKids400 f.frame)) : Checker408.Result :=
  let dict : Dictionary := .node f.frame.decl.id kids.1
  ⟨dictionaryTree dict,.selected dict,writes ++ exactForestWrites508 kids.2⟩

def emitOriginalAuthoredWhere526 {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (gate : Option PreElection485)
    (frames : List (PhysicalOriginalFrame509 p)) : Option Checker408.Result := do
  let f ← readSelectedOutputFrame526 read gate
  let writes ← produceAuthoredOutputs526 f.2.frame f.2.ready.identified
  let table ← sourceComputedWhereTable526 frames
  let requests := frameWhereKids400 f.2.frame
  let wire ← producePlainForestFromCatalogue524 table requests
  let kids ← replayOriginalForest509 (readOriginalEventTable509 table) requests wire
  pure (originalAuthoredResult526 f.2 frames writes kids)

def ExactOriginalAuthoredWhere526 {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (gate : Option PreElection485)
    (frames : List (PhysicalOriginalFrame509 p)) (r : Checker408.Result) : Prop :=
  ∃ (table : List (PhysicalEvent509 (originalWhereSource526 frames))),
    sourceComputedWhereTable526 frames = some table ∧ checkDistinctActualSiblingRequests523 table = true ∧
    ∃ (chosen : Seat524) (f : SelectedOutputFrame526 read chosen) (writes : List Check408.Write)
      (kids : BuiltForest509 (originalWhereSource526 frames) (frameWhereKids400 f.frame)),
      ExactG10Winner524 read gate chosen ∧ ExactAuthoredOutputTape526 f.frame writes ∧
      OriginalForestAddressed509 (readOriginalEventTable509 table) kids.2 ∧
      r = originalAuthoredResult526 f frames writes kids

theorem the_complete_default_and_explicit_report_and_where_forest_reflect_the_original_typed_sources526
    {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s) (gate : Option PreElection485)
    (frames : List (PhysicalOriginalFrame509 p)) (r : Checker408.Result) :
    emitOriginalAuthoredWhere526 read gate frames = some r ↔
      ExactOriginalAuthoredWhere526 read gate frames r := by
  constructor
  · intro ran
    obtain ⟨⟨chosen,f⟩,atRoot,rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨written,source,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨table,gotTable,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨wire,wired,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨kids,gotKids,done⟩ := Option.bind_eq_some_iff.mp rest
    have distinct : checkDistinctActualSiblingRequests523 table = true := by
      cases check : checkDistinctActualSiblingRequests523 table
      · simp [producePlainForestFromCatalogue524,check] at wired
      · rfl
    exact ⟨table,gotTable,distinct,chosen,f,written,kids,
      (selected_output_frame_reflects_original_complete_head_election526 ..).mp atRoot,
      (output_tape_compiler_reflects_every_original_body_at_its_original_order526 ..).mp source,
      a_replayed_forest_uses_only_exact_catalogue_events509 _ _ wire kids gotKids,(Option.some.inj done).symm⟩
  · rintro ⟨table,gotTable,distinct,chosen,f,written,kids,elect,source,address,rfl⟩
    have atRoot := (selected_output_frame_reflects_original_complete_head_election526 read gate chosen f).mpr elect
    have compiled := (output_tape_compiler_reflects_every_original_body_at_its_original_order526
      f.frame f.ready.identified written).mpr source
    obtain ⟨wire,found,replayed⟩ :=
      every_exact_child_forest_reconstructs_without_claimed_numeric_addresses524 table distinct kids.2 address
    simp [emitOriginalAuthoredWhere526,atRoot,compiled,gotTable,found,replayed]

end Yulang.GeneralDeclarativeI65.I72.OriginalDefault526
