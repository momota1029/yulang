import Yulang.GeneralDeclarativeI65I74G11ElectedExplicitFrame525

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open MergedAmbiguity522
open OriginalElection524
open CandidateTape485
open ResidualScope508
open GeneralDeclarativeI65 (frameWhereKids400)
open GeneralDeclarativeWitnessTree349 (dictionaryTree)
open CommonRoleOutermostResolver (Dictionary)

def explicitResultWithChildren525 {p : FullProblem} {s : SourceLedger502 p}
    {read : G09OriginalReader522 s} {chosen : Seat524} (f : ElectedExplicitFrame525 read chosen)
    (writes : List Check408.Write) (kids : BuiltForest509 p (frameWhereKids400 f.source.frame)) : Checker408.Result :=
  let d : Dictionary := .node f.decl.id kids.1
  ⟨dictionaryTree d,.selected d,writes ++ exactForestWrites508 kids.2⟩

def emitExplicitFromEventTable525 {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (gate : Option PreElection485)
    (events : List (PhysicalEvent509 p)) : Option Checker408.Result := do
  let f ← readSelectedSyntax525 read gate
  let writes ← produceExplicitWritesFromSyntax525 f.2.source.frame f.2.source.ready.identified
  let requested := frameWhereKids400 f.2.source.frame
  let w ← producePlainForestFromCatalogue524 events requested
  let kids ← replayOriginalForest509 (readOriginalEventTable509 events) requested w
  pure (explicitResultWithChildren525 f.2 writes kids)

def ExactExplicitWithWhere525 {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (gate : Option PreElection485) (children : ReadActualEvents509 p)
    (r : Checker408.Result) : Prop :=
  ∃ (chosen : Seat524) (f : ElectedExplicitFrame525 read chosen) (writes : List Check408.Write)
    (kids : BuiltForest509 p (frameWhereKids400 f.source.frame)),
    ExactG10Winner524 read gate chosen ∧ IndependentExplicitSource525 f.source.frame writes ∧
    OriginalForestAddressed509 children kids.2 ∧ r = explicitResultWithChildren525 f writes kids

theorem emitted_explicit_report_uses_only_the_original_election_source_RHS_and_literal_where_order525
    {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s)
    (gate : Option PreElection485) (events : List (PhysicalEvent509 p))
    (distinct : checkDistinctActualSiblingRequests523 events = true) (r : Checker408.Result) :
    emitExplicitFromEventTable525 read gate events = some r ↔
      ExactExplicitWithWhere525 read gate (readOriginalEventTable509 events) r := by
  constructor
  · intro ran
    obtain ⟨⟨chosen,f⟩,elected,rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨writes,wrote,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨wire,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨kids,actual,rst⟩ := Option.bind_eq_some_iff.mp rest
    exact ⟨chosen,f,writes,kids,(a_selected_explicit_frame_comes_from_the_same_complete_ordered_election525 ..).mp elected,
      (source_derived_explicit_writer_is_exact_for_independent_scope_and_lexical_RHS525 ..).mp wrote,
      a_replayed_forest_uses_only_exact_catalogue_events509 _ _ wire kids actual,
      (Option.some.inj rst).symm⟩
  · rintro ⟨chosen,f,writes,kids,elect,source,addressed,rfl⟩
    obtain ⟨w,compiled,replay⟩ :=
      every_exact_child_forest_reconstructs_without_claimed_numeric_addresses524 events distinct kids.2 addressed
    have elected := (a_selected_explicit_frame_comes_from_the_same_complete_ordered_election525 read gate chosen f).mpr elect
    have ran := (source_derived_explicit_writer_is_exact_for_independent_scope_and_lexical_RHS525
      f.source.frame f.source.ready.identified writes).mpr source
    unfold emitExplicitFromEventTable525
    rw [elected]
    simp [ran,compiled,replay]

def emitExplicitFromOriginalFrames525 {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (gate : Option PreElection485)
    (frames : List (PhysicalOriginalFrame509 p)) : Option Checker408.Result := do
  let table ← realizeG09PhysicalFrameTable523 frames
  emitExplicitFromEventTable525 read gate table

theorem actual_child_frames_suffice_to_reconstruct_the_exact_explicit_report525
    {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s)
    (gate : Option PreElection485) (frames : List (PhysicalOriginalFrame509 p))
    (events : List (PhysicalEvent509 p)) (built : realizeG09PhysicalFrameTable523 frames = some events)
    (distinct : checkDistinctActualSiblingRequests523 events = true) (r : Checker408.Result) :
    emitExplicitFromOriginalFrames525 read gate frames = some r ↔
      ExactExplicitWithWhere525 read gate (readEventFromActualFrameTable509 frames) r := by
  have same := (actual_frame_realization_keeps_each_whole_request_at_its_literal_index523 frames events built).2
  rw [←same]
  simpa only [emitExplicitFromOriginalFrames525,built,Bind.bind,Option.bind] using
    emitted_explicit_report_uses_only_the_original_election_source_RHS_and_literal_where_order525 read gate events distinct r

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525
