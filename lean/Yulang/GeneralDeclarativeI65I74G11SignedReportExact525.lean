import Yulang.GeneralDeclarativeI65I74G11SignedPlainSyntax525
import Yulang.GeneralDeclarativeI65I74G11OriginalReportPostfit525

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open MergedAmbiguity522
open OriginalElection524
open WholeMerge517
open CandidateTape485
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open ResidualScope508
open GeneralDeclarativeI65 (frameWhereKids400)
open GeneralDeclarativeWitnessTree349 (dictionaryTree)

def signedPlainResult525 {p : FullProblem} {s : SourceLedger502 p} {read : G09OriginalReader522 s}
    {chosen : Seat524} (f : ElectedPlainSyntax525 read chosen) (writes : List Check408.Write)
    (kids : BuiltForest509 p (frameWhereKids400 f.source.frame)) : Checker408.Result :=
  let d := CommonRoleOutermostResolver.Dictionary.node f.decl.id kids.1
  ⟨dictionaryTree d,.selected d,writes ++ exactForestWrites508 kids.2⟩

def ExactSignedPlainSyntax525 {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (frames : List (PhysicalOriginalFrame509 p)) (r : Checker408.Result) : Prop :=
  ∃ table, realizeG09PhysicalFrameTable523 frames = some table ∧ checkDistinctActualSiblingRequests523 table = true ∧
    ∃ (chosen : Seat524) (f : ElectedPlainSyntax525 read chosen) (writes : List Check408.Write)
      (kids : BuiltForest509 p (frameWhereKids400 f.source.frame)),
      signedOriginalSeat524 read gd pos rel coords permit receipt = some chosen ∧
      IndependentExplicitSource525 f.source.frame writes ∧
      OriginalForestAddressed509 (readOriginalEventTable509 table) kids.2 ∧
      r = signedPlainResult525 f writes kids

theorem the_signed_plain_output_producer_has_the_exact_independent_source_and_original_forest525
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (frames : List (PhysicalOriginalFrame509 p)) (r : Checker408.Result) :
    emitSignedPlainSyntax525 read gd pos rel coords permit receipt frames = some r ↔
      ExactSignedPlainSyntax525 read gd pos rel coords permit receipt frames r := by
  unfold emitSignedPlainSyntax525
  rw [signed_preflight_first_has_exactly_the_same_g10_head_decision524]
  constructor
  · intro ran
    obtain ⟨chosen,elect,rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨f,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨written,computed,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨table,built,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨wire,prepared,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨kids,replayed,done⟩ := Option.bind_eq_some_iff.mp rest
    have distinct : checkDistinctActualSiblingRequests523 table = true := by
      cases h : checkDistinctActualSiblingRequests523 table
      · simp [producePlainForestFromCatalogue524,h] at prepared
      · rfl
    refine ⟨table,built,distinct,chosen,f,written,kids,elect,
      (source_derived_explicit_writer_is_exact_for_independent_scope_and_lexical_RHS525 ..).mp computed,
      a_replayed_forest_uses_only_exact_catalogue_events509 _ _ wire kids replayed,?_⟩
    exact (Option.some.inj done).symm
  · rintro ⟨table,built,distinct,chosen,f,written,kids,elected,body,here,rfl⟩
    have readFrame := the_original_plain_head_is_read_back_before_compiling_its_outputs525 f
    have compiled := (source_derived_explicit_writer_is_exact_for_independent_scope_and_lexical_RHS525
      f.source.frame f.source.ready.identified written).mpr body
    obtain ⟨wire,found,replayed⟩ :=
      every_exact_child_forest_reconstructs_without_claimed_numeric_addresses524 table distinct kids.2 here
    simp [elected,readFrame,compiled,built,found,replayed,signedPlainResult525]

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525
