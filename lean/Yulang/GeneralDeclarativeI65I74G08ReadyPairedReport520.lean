import Yulang.GeneralDeclarativeI65I74G08ReadyPairedSelection520

set_option maxHeartbeats 35000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CandidateTape485
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open ResidualScope508 (ReadActualEvents509 ForestCode509 BuiltForest509 OriginalForestAddressed509 appendExactRows509)
open GeneralDeclarativeWitnessTree349 (dictionaryTree)

def readReadyPairedPlainBody520 {p : FullProblem} (s : SourceLedger502 p)
    (req : ExplicitOriginalRivalRequests520 p (PlainSourceRows518 s))
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) :
    Option (SelectedG08Cell518 p (PlainSourceRows518 s) × LiteralG08Body518 p.old.state p.old.root) := do
  let t ← readReadyPairedRoster520 s req 0 (visible485 p)
  let selected ← electReadyPairedRoster520 t gd pos rel coords permit receipt
  let body ← readElectedPlainBody518 selected
  some (selected,body)

def checkReadyPairedPlainReport520 {p : FullProblem} (s : SourceLedger502 p)
    (req : ExplicitOriginalRivalRequests520 p (PlainSourceRows518 s)) (children : ReadActualEvents509 p)
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (r : Checker408.Result) (fc : ForestCode509) : Bool :=
  match readReadyPairedPlainBody520 s req gd pos rel coords permit receipt with
  | none => false
  | some (_,b) => checkPlainRootWithOriginalWhere518 children b r fc

/-- The paired-ready format only extends the negative source evidence
format. A passing report must still reread the full originally scoped
tape, and the positive body remains ordinary whole-plain. -/
theorem every_ready_paired_report_preserves_its_full_original_roster_where_and_postfit_model_meaning520
    {p : FullProblem} (s : SourceLedger502 p)
    (req : ExplicitOriginalRivalRequests520 p (PlainSourceRows518 s)) (children : ReadActualEvents509 p)
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (Authorized : Nat → CandidateVisitKey485 n → Prop)
    (law : ∀ o k, permit o k = true ↔ Authorized o k)
    (report : Checker408.Result) (fc : ForestCode509)
    (ran : checkReadyPairedPlainReport520 s req children gd pos rel coords permit receipt report fc = true) :
    ∃ (t : ReadyPairedRoster520 s (PlainSourceRows518 s) 0 (visible485 p))
        (c : SelectedG08Cell518 p (PlainSourceRows518 s)) (body : LiteralG08Body518 p.old.state p.old.root)
        (forest : BuiltForest509 p body.kids),
      HasReadCompletePairedRoster520 req t ∧
      electReadyPairedRoster520 t gd pos rel coords permit receipt = some c ∧
      (∀ i : Fin (visible485 p).length, ¬ IndependentOpenReturn519 p gd pos rel coords Authorized i.val) ∧
      OriginalForestAddressed509 children forest.2 ∧
      report.tree = dictionaryTree (literalPlainRootDictionary518 body forest) ∧
      report.verdict = .selected (literalPlainRootDictionary518 body forest) ∧
      report.writes = literalPlainRootWrites518 body forest ∧
      ∀ m : I72.Model, FitsFull (appendExactRows509 p (literalPlainRootRows518 body forest)).state m →
        FitsFull p.state m ∧
        (∀ j : Fin p.old.root.demand.arguments.length, PlainArgumentModelEvidence518 body.frame m j.val) ∧
        (∀ row ∈ literalPlainRootRows518 body forest, row.Means m) := by
  cases elected : readReadyPairedPlainBody520 s req gd pos rel coords permit receipt with
  | none => simp [checkReadyPairedPlainReport520,elected] at ran
  | some result =>
    obtain ⟨c,b⟩ := result
    obtain ⟨_,kids,addresses,tree,picked,writes⟩ :=
      (plain_root_and_legacy_kids_have_a_numeric_where_witness_iff_the_exact_original_report518 children b report).mp
        ⟨fc,by simpa [checkReadyPairedPlainReport520,elected] using ran⟩
    obtain ⟨t,readRoster,afterRead⟩ := Option.bind_eq_some_iff.mp elected
    obtain ⟨c',selected,afterElection⟩ := Option.bind_eq_some_iff.mp afterRead
    obtain ⟨b',body,exactPair⟩ := Option.bind_eq_some_iff.mp afterElection
    rcases Prod.mk.inj (Option.some.inj exactPair) with ⟨rfl,rfl⟩
    obtain ⟨positive,_,frame,_,_,_⟩ :=
      after_election_B6_read_does_not_replace_any_literal_source_frame_or_where_address518 c' b' body
    refine ⟨t,c',b',kids,(a_paired_roster_roundtrips_iff_every_actual_visible_cell_has_its_same_explicit_assessment520
      s req t).mp readRoster,selected,?_,addresses,tree,picked,writes,?_⟩
    · intro i recur
      rw [an_independently_authorized_signed_return_still_blocks_every_ready_paired_election520
        t gd pos rel coords permit receipt Authorized law i recur] at selected
      cases selected
    · intro m fit
      obtain ⟨prior,rows⟩ := every_original_write_of_this_plain_root_report_means_its_same_target_in_all_postfits518 b' kids m fit
      exact ⟨prior,frame.symm ▸ all_arguments_of_the_admitted_plain_candidate_have_original_head_meaning_together518
        positive.completeHead m prior.1,rows⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
