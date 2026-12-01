import Yulang.GeneralDeclarativeI65I74G10PlainBody524

namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open MergedAmbiguity522 (G09OriginalReader522)
open WholeMerge517
open CandidateTape485
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open ResidualScope508 (ReadActualEvents509 ForestCode509 BuiltForest509 OriginalForestAddressed509 appendExactRows509)
open GeneralDeclarativeWitnessTree349 (dictionaryTree)

def checkSignedG10PlainReport524 {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (children : ReadActualEvents509 p)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (report : Checker408.Result) (wire : ForestCode509) : Bool :=
  match readSignedG10PlainBody524 read gd pos rel coords permit receipt with
  | none => false
  | some committed => checkPlainRootWithOriginalWhere518 children committed.2.body report wire

theorem a_g10_plain_report_has_an_exact_forest_iff_it_is_the_same_original_winner_and_same_writes524
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (children : ReadActualEvents509 p)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (r : Checker408.Result) :
    (∃ w, checkSignedG10PlainReport524 read children gd pos rel coords permit receipt r w = true) ↔
      ∃ (chosen : Seat524) (b : OriginalPlainBody524 read chosen),
        signedOriginalSeat524 read gd pos rel coords permit receipt = some chosen ∧
        ExactPlainRootWithOriginalWhere518 children b.body r := by
  constructor
  · rintro ⟨wire,accepted⟩
    cases h : readSignedG10PlainBody524 read gd pos rel coords permit receipt with
    | none => simp [checkSignedG10PlainReport524,h] at accepted
    | some body =>
      refine ⟨body.1,body.2,any_g10_plain_body_comes_after_the_same_source_winner524
        read gd pos rel coords permit receipt body.1 body.2 h,?_⟩
      exact (plain_root_and_legacy_kids_have_a_numeric_where_witness_iff_the_exact_original_report518
        children body.2.body r).mp ⟨wire,by simpa [checkSignedG10PlainReport524,h] using accepted⟩
  · rintro ⟨chosen,body,yes,exact⟩
    have ran : readSignedG10PlainBody524 read gd pos rel coords permit receipt = some ⟨chosen,body⟩ := by
      simp [readSignedG10PlainBody524,yes,precise_plain_body_replays_at_its_original_elected_seat524 body]
    obtain ⟨w,ok⟩ := (plain_root_and_legacy_kids_have_a_numeric_where_witness_iff_the_exact_original_report518
      children body.body r).mpr exact
    exact ⟨w,by simpa [checkSignedG10PlainReport524,ran] using ok⟩

theorem a_checked_g10_plain_report_preserves_original_input_and_exact_b6_in_every_postfit524
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (children : ReadActualEvents509 p)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (r : Checker408.Result) (w : ForestCode509)
    (checked : checkSignedG10PlainReport524 read children gd pos rel coords permit receipt r w = true) :
    ∃ (chosen : Seat524) (b : OriginalPlainBody524 read chosen) (kids : BuiltForest509 p b.body.kids),
      signedOriginalSeat524 read gd pos rel coords permit receipt = some chosen ∧
      OriginalForestAddressed509 children kids.2 ∧
      r.tree = dictionaryTree (literalPlainRootDictionary518 b.body kids) ∧
      r.verdict = .selected (literalPlainRootDictionary518 b.body kids) ∧
      r.writes = literalPlainRootWrites518 b.body kids ∧
      (∀ m : I72.Model, FitsFull (appendExactRows509 p (literalPlainRootRows518 b.body kids)).state m →
        FitsFull p.state m ∧
        (∀ j : Fin p.old.root.demand.arguments.length, PlainArgumentModelEvidence518 b.body.frame m j.val) ∧
        ∀ row ∈ literalPlainRootRows518 b.body kids, row.Means m) := by
  obtain ⟨chosen,b,pick,_,kids,original,tree,verdict,rows⟩ :=
    (a_g10_plain_report_has_an_exact_forest_iff_it_is_the_same_original_winner_and_same_writes524
      read children gd pos rel coords permit receipt r).mp ⟨w,checked⟩
  refine ⟨chosen,b,kids,pick,original,tree,verdict,rows,?_⟩
  intro m fit
  obtain ⟨before,means⟩ := every_original_write_of_this_plain_root_report_means_its_same_target_in_all_postfits518
    b.body kids m fit
  have exactFrame := (the_g10_plain_body_does_not_replace_the_authored_frame_or_child_addresses524 b).1
  exact ⟨before,exactFrame.symm ▸
    all_arguments_of_the_admitted_plain_candidate_have_original_head_meaning_together518
      b.source.completeHead m before.1,means⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524
