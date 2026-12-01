import Yulang.GeneralDeclarativeI65I74G08OpenAuthorityMeaning519
import Yulang.GeneralDeclarativeI65I74G08PlainOnlyPostfitReport518

set_option maxHeartbeats 35000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open CandidateTape485
open SourceSupport502 (SourceLedger502)
open ResidualScope508 (ReadActualEvents509 ForestCode509 BuiltForest509 OriginalForestAddressed509 appendExactRows509)
open GeneralDeclarativeWitnessTree349 (dictionaryTree)

def readOpenSignedElectedPlainBody519 {p : FullProblem} (s : SourceLedger502 p)
    (read : OriginalCandidateReader518 p (PlainSourceRows518 s))
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n)) (allow : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) :
    Option (SelectedG08Cell518 p (PlainSourceRows518 s) × LiteralG08Body518 p.old.state p.old.root) := do
  let tape ← readActualG08Roster518 read 0 (visible485 p)
  let checked ← selectWithOpenSignedRoster519 tape gd pos rel coords allow receipt
  let body ← readElectedPlainBody518 checked
  some (checked,body)

theorem an_open_signed_winner_reads_only_the_same_whole_plain_B6_and_keeps_every_original_rival519
    {p : FullProblem} (s : SourceLedger502 p) (read : OriginalCandidateReader518 p (PlainSourceRows518 s))
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n)) (allow : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (Authorized : Nat → CandidateVisitKey485 n → Prop)
    (law : ∀ ord key, allow ord key = true ↔ Authorized ord key)
    (c : SelectedG08Cell518 p (PlainSourceRows518 s)) (b : LiteralG08Body518 p.old.state p.old.root)
    (ran : readOpenSignedElectedPlainBody519 s read gd pos rel coords allow receipt = some (c,b)) :
    (∃ t : ActualG08Roster518 p (PlainSourceRows518 s) 0 (visible485 p),
      HasReadAllActualG08Slots518 read t ∧
      ActualG08UniqueSelection518 t (gateOpenRoster519 p gd pos rel coords allow receipt) c) ∧
    (∀ i : Fin (visible485 p).length, ¬ IndependentOpenReturn519 p gd pos rel coords Authorized i.val) ∧
    ∃ a : PlainCandidateAtOriginalSlot518 p (PlainSourceRows518 s) c.raw c.decl,
      c.evidence = .wholePlain a ∧ b.frame = a.frame ∧
      b.kids = GeneralDeclarativeI65.frameWhereKids400 a.frame := by
  obtain ⟨t,seen,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨one,picked,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨body,original,final⟩ := Option.bind_eq_some_iff.mp ran
  rcases Prod.mk.inj (Option.some.inj final) with ⟨rfl,rfl⟩
  have pick := (g08_unique_selection_is_exactly_full_original_signed_safe_tape_and_single_hit518 t _ _).mp picked
  refine ⟨⟨t,successful_G08_roster_reads_each_actual_candidate_without_substituting_a_diagnostic518 read t seen,pick⟩,?_,?_⟩
  · intro i returns
    have bad := the_explicit_open_gate_never_overrides_an_independent_required_return519
      t gd pos rel coords allow receipt Authorized law i returns
    rw [bad] at picked
    cases picked
  · obtain ⟨a,lane,frame,kids,_,_⟩ :=
      after_election_B6_read_does_not_replace_any_literal_source_frame_or_where_address518 one body original
    exact ⟨a,lane,frame,kids⟩

def checkOpenSignedPlainReport519 {p : FullProblem} (s : SourceLedger502 p)
    (read : OriginalCandidateReader518 p (PlainSourceRows518 s)) (children : ReadActualEvents509 p)
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n)) (allow : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (r : Checker408.Result) (w : ForestCode509) : Bool :=
  match readOpenSignedElectedPlainBody519 s read gd pos rel coords allow receipt with
  | none => false
  | some (_,b) => checkPlainRootWithOriginalWhere518 children b r w

theorem open_signed_report_has_its_exact_source_where_and_all_fixed_targets_in_postfits519
    {p : FullProblem} (s : SourceLedger502 p)
    (read : OriginalCandidateReader518 p (PlainSourceRows518 s)) (children : ReadActualEvents509 p)
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n)) (allow : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (r : Checker408.Result) (w : ForestCode509)
    (run : checkOpenSignedPlainReport519 s read children gd pos rel coords allow receipt r w = true) :
    ∃ (c : SelectedG08Cell518 p (PlainSourceRows518 s)) (b : LiteralG08Body518 p.old.state p.old.root)
        (kids : BuiltForest509 p b.kids),
      readOpenSignedElectedPlainBody519 s read gd pos rel coords allow receipt = some (c,b) ∧
      OriginalForestAddressed509 children kids.2 ∧
      r.tree = dictionaryTree (literalPlainRootDictionary518 b kids) ∧
      r.verdict = .selected (literalPlainRootDictionary518 b kids) ∧ r.writes = literalPlainRootWrites518 b kids ∧
      ∀ m : I72.Model, FitsFull (appendExactRows509 p (literalPlainRootRows518 b kids)).state m →
        FitsFull p.state m ∧
        (∀ j : Fin p.old.root.demand.arguments.length, PlainArgumentModelEvidence518 b.frame m j.val) ∧
        (∀ row ∈ literalPlainRootRows518 b kids, row.Means m) := by
  cases elected : readOpenSignedElectedPlainBody519 s read gd pos rel coords allow receipt with
  | none => simp [checkOpenSignedPlainReport519,elected] at run
  | some candidate =>
    obtain ⟨c,b⟩ := candidate
    obtain ⟨_,kids,atKids,tree,pick,writes⟩ :=
      (plain_root_and_legacy_kids_have_a_numeric_where_witness_iff_the_exact_original_report518 children b r).mp
        ⟨w,by simpa [checkOpenSignedPlainReport519,elected] using run⟩
    obtain ⟨_,_,a,_,frame,_⟩ := an_open_signed_winner_reads_only_the_same_whole_plain_B6_and_keeps_every_original_rival519
      s read gd pos rel coords allow receipt (fun ord key => allow ord key = true) (fun _ _ => Iff.rfl) c b elected
    refine ⟨c,b,kids,rfl,atKids,tree,pick,writes,?_⟩
    intro m fit
    have same := every_original_write_of_this_plain_root_report_means_its_same_target_in_all_postfits518 b kids m fit
    exact ⟨same.1,frame.symm ▸ all_arguments_of_the_admitted_plain_candidate_have_original_head_meaning_together518
      a.completeHead m same.1.1,same.2⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
