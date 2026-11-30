import Yulang.GeneralDeclarativeI65I74G11ChildCatalogueExact525

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open MergedAmbiguity522 (G09OriginalReader522 checkDistinctActualSiblingRequests523)
open OriginalElection524
open CandidateTape485
open ResidualScope508
open GeneralDeclarativeI65 (frameWhereKids400)
open GeneralDeclarativeWitnessTree349 (dictionaryTree)

def originalChildSourceProblem525 {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p)) : FullProblem :=
  enrichFullProblem525 p (sourceAtlasFromOriginalFrames525 frames)

def resultWithComputedWhere525 {p : FullProblem} {s : SourceLedger502 p} {read : G09OriginalReader522 s}
    {chosen : Seat524} (f : ElectedExplicitFrame525 read chosen)
    (frames : List (PhysicalOriginalFrame509 p)) (writes : List Check408.Write)
    (kids : BuiltForest509 (originalChildSourceProblem525 frames) (frameWhereKids400 f.source.frame)) :
    Checker408.Result :=
  let d := CommonRoleOutermostResolver.Dictionary.node f.decl.id kids.1
  ⟨dictionaryTree d,.selected d,writes ++ exactForestWrites508 kids.2⟩

def emitExplicitWithComputedWhere525 {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (gate : Option PreElection485)
    (frames : List (PhysicalOriginalFrame509 p)) : Option Checker408.Result := do
  let f ← readSelectedSyntax525 read gate
  let writes ← produceExplicitWritesFromSyntax525 f.2.source.frame f.2.source.ready.identified
  let table ← enrichedSourceChildTable525 frames
  let requests := frameWhereKids400 f.2.source.frame
  let wire ← producePlainForestFromCatalogue524 table requests
  let kids ← replayOriginalForest509 (readOriginalEventTable509 table) requests wire
  pure (resultWithComputedWhere525 f.2 frames writes kids)

def ExactComputedWhereExplicit525 {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (gate : Option PreElection485)
    (frames : List (PhysicalOriginalFrame509 p)) (r : Checker408.Result) : Prop :=
  ∃ (table : List (PhysicalEvent509 (originalChildSourceProblem525 frames))),
    enrichedSourceChildTable525 frames = some table ∧ checkDistinctActualSiblingRequests523 table = true ∧
    ∃ (chosen : Seat524) (f : ElectedExplicitFrame525 read chosen) (writes : List Check408.Write)
      (kids : BuiltForest509 (originalChildSourceProblem525 frames) (frameWhereKids400 f.source.frame)),
      ExactG10Winner524 read gate chosen ∧ IndependentExplicitSource525 f.source.frame writes ∧
      OriginalForestAddressed509 (readOriginalEventTable509 table) kids.2 ∧
      r = resultWithComputedWhere525 f frames writes kids

theorem explicit_parent_and_computed_child_atlas_reconstruct_the_same_full_original_where_report525
    {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s) (gate : Option PreElection485)
    (frames : List (PhysicalOriginalFrame509 p)) (r : Checker408.Result) :
    emitExplicitWithComputedWhere525 read gate frames = some r ↔
      ExactComputedWhereExplicit525 read gate frames r := by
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
      (a_selected_explicit_frame_comes_from_the_same_complete_ordered_election525 ..).mp atRoot,
      (source_derived_explicit_writer_is_exact_for_independent_scope_and_lexical_RHS525 ..).mp source,
      a_replayed_forest_uses_only_exact_catalogue_events509 _ _ wire kids gotKids,(Option.some.inj done).symm⟩
  · rintro ⟨table,gotTable,distinct,chosen,f,written,kids,elect,source,address,rfl⟩
    have atRoot := (a_selected_explicit_frame_comes_from_the_same_complete_ordered_election525 read gate chosen f).mpr elect
    have compiled := (source_derived_explicit_writer_is_exact_for_independent_scope_and_lexical_RHS525
      f.source.frame f.source.ready.identified written).mpr source
    obtain ⟨wire,found,replayed⟩ :=
      every_exact_child_forest_reconstructs_without_claimed_numeric_addresses524 table distinct kids.2 address
    simp [emitExplicitWithComputedWhere525,atRoot,compiled,gotTable,found,replayed]

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525
