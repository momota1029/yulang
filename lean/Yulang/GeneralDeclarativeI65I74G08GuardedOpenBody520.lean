import Yulang.GeneralDeclarativeI65I74G08GuardedRosterExact520
import Yulang.GeneralDeclarativeI65I74G08OpenSignedBodyReport519

set_option maxHeartbeats 36000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open CandidateTape485
open ResidualScope508 (ReadActualEvents509 ForestCode509 BuiltForest509 OriginalForestAddressed509 appendExactRows509)
open GeneralDeclarativeWitnessTree349 (dictionaryTree)

def readGuardedOpenPlainBody520 {p : FullProblem} (s : SourceLedger502 p)
    (wire : OriginalAssessmentInput520 p (PlainSourceRows518 s))
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n)) (allow : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) :
    Option (SelectedG08Cell518 p (PlainSourceRows518 s) × LiteralG08Body518 p.old.state p.old.root) := do
  let t ← readGuardedG08Roster520 (readGuardedAssessment520 s wire) 0 (visible485 p)
  let chosen ← electGuardedOpenRoster520 t gd pos rel coords allow receipt
  let body ← readElectedPlainBody518 chosen
  pure (chosen,body)

theorem the_checked_mixed_body_retains_its_original_winner_and_every_read_original_slot520
    {p : FullProblem} (s : SourceLedger502 p) (wire : OriginalAssessmentInput520 p (PlainSourceRows518 s))
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n)) (allow : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (Allowed : Nat → CandidateVisitKey485 n → Prop)
    (law : ∀ ord key, allow ord key = true ↔ Allowed ord key)
    {c : SelectedG08Cell518 p (PlainSourceRows518 s)} {b : LiteralG08Body518 p.old.state p.old.root}
    (run : readGuardedOpenPlainBody520 s wire gd pos rel coords allow receipt = some (c,b)) :
    (∃ t : GuardedG08Roster520 s (PlainSourceRows518 s) 0 (visible485 p),
      EveryGuardedSlotRead520 (readGuardedAssessment520 s wire) t ∧
      electGuardedOpenRoster520 t gd pos rel coords allow receipt = some c) ∧
    (∀ i : Fin (visible485 p).length, ¬ IndependentOpenReturn519 p gd pos rel coords Allowed i.val) ∧
    ∃ a : PlainCandidateAtOriginalSlot518 p (PlainSourceRows518 s) c.raw c.decl,
      c.evidence = .wholePlain a ∧ b.frame = a.frame ∧
      b.kids = GeneralDeclarativeI65.frameWhereKids400 a.frame := by
  obtain ⟨t,tape,rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨one,selected,remaining⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨body,elected,recorded⟩ := Option.bind_eq_some_iff.mp remaining
  rcases Prod.mk.inj (Option.some.inj recorded) with ⟨rfl,rfl⟩
  obtain ⟨a,lane,frame,kids,_,_⟩ :=
    after_election_B6_read_does_not_replace_any_literal_source_frame_or_where_address518 one body elected
  exact ⟨⟨t,(complete_guarded_tape_roundtrips_iff_every_actual_slot_reads_back520 ..).mp tape,selected⟩,
    every_signed_guarded_winner_has_no_independently_authorized_original_return520 t gd pos rel coords allow
      receipt Allowed law one selected, ⟨a,lane,frame,kids⟩⟩

def checkGuardedOpenPlainReport520 {p : FullProblem} (s : SourceLedger502 p)
    (wire : OriginalAssessmentInput520 p (PlainSourceRows518 s)) (children : ReadActualEvents509 p)
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n)) (allow : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (r : Checker408.Result) (w : ForestCode509) : Bool :=
  match readGuardedOpenPlainBody520 s wire gd pos rel coords allow receipt with
  | none => false
  | some (_,b) => checkPlainRootWithOriginalWhere518 children b r w

theorem each_checked_guarded_mixed_report_reads_the_same_literal_children_and_write_semantics_in_all_postfits520
    {p : FullProblem} (s : SourceLedger502 p) (wire : OriginalAssessmentInput520 p (PlainSourceRows518 s))
    (children : ReadActualEvents509 p) {n : Nat} (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (allow : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (r : Checker408.Result) (w : ForestCode509)
    (run : checkGuardedOpenPlainReport520 s wire children gd pos rel coords allow receipt r w = true) :
    ∃ (c : SelectedG08Cell518 p (PlainSourceRows518 s)) (b : LiteralG08Body518 p.old.state p.old.root)
        (kids : BuiltForest509 p b.kids),
      readGuardedOpenPlainBody520 s wire gd pos rel coords allow receipt = some (c,b) ∧
      OriginalForestAddressed509 children kids.2 ∧
      r.tree = dictionaryTree (literalPlainRootDictionary518 b kids) ∧
      r.verdict = .selected (literalPlainRootDictionary518 b kids) ∧ r.writes = literalPlainRootWrites518 b kids ∧
      ∀ m : I72.Model, FitsFull (appendExactRows509 p (literalPlainRootRows518 b kids)).state m →
        FitsFull p.state m ∧
        (∀ j : Fin p.old.root.demand.arguments.length, PlainArgumentModelEvidence518 b.frame m j.val) ∧
        (∀ row ∈ literalPlainRootRows518 b kids, row.Means m) := by
  cases checked : readGuardedOpenPlainBody520 s wire gd pos rel coords allow receipt with
  | none => simp [checkGuardedOpenPlainReport520,checked] at run
  | some pair =>
    obtain ⟨c,b⟩ := pair
    obtain ⟨_,kids,atKids,tree,pick,writes⟩ :=
      (plain_root_and_legacy_kids_have_a_numeric_where_witness_iff_the_exact_original_report518 children b r).mp
        ⟨w,by simpa [checkGuardedOpenPlainReport520,checked] using run⟩
    obtain ⟨_,_,a,_,frame,_⟩ :=
      the_checked_mixed_body_retains_its_original_winner_and_every_read_original_slot520
        s wire gd pos rel coords allow receipt (fun ord key => allow ord key = true) (fun _ _ => Iff.rfl) checked
    refine ⟨c,b,kids,rfl,atKids,tree,pick,writes,?_⟩
    intro m fit
    obtain ⟨base,all⟩ := every_original_write_of_this_plain_root_report_means_its_same_target_in_all_postfits518 b kids m fit
    exact ⟨base,frame.symm ▸ all_arguments_of_the_admitted_plain_candidate_have_original_head_meaning_together518
      a.completeHead m base.1,all⟩

theorem every_original_mixed_forest_and_exact_written_report_has_a_numeric_report_witness520
    {p : FullProblem} (s : SourceLedger502 p) (wire : OriginalAssessmentInput520 p (PlainSourceRows518 s))
    (children : ReadActualEvents509 p) {n : Nat} (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (allow : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (r : Checker408.Result)
    {c : SelectedG08Cell518 p (PlainSourceRows518 s)} {b : LiteralG08Body518 p.old.state p.old.root}
    (known : readGuardedOpenPlainBody520 s wire gd pos rel coords allow receipt = some (c,b))
    (kids : BuiltForest509 p b.kids) (atKids : OriginalForestAddressed509 children kids.2)
    (tree : r.tree = dictionaryTree (literalPlainRootDictionary518 b kids))
    (pick : r.verdict = .selected (literalPlainRootDictionary518 b kids))
    (writes : r.writes = literalPlainRootWrites518 b kids) :
    ∃ w, checkGuardedOpenPlainReport520 s wire children gd pos rel coords allow receipt r w = true := by
  obtain ⟨t,_reads,selected⟩ := Option.bind_eq_some_iff.mp known
  obtain ⟨_,chosen,_tail⟩ := Option.bind_eq_some_iff.mp selected
  have raw := ((the_guarded_summary_selects_exactly_one_actual_positive_after_raw_and_signed_safety520 ..
    ).mp chosen).1
  have no : ¬RootCycle p.old.state p.old.root := fun cycle =>
    raw ((OpenTail414.check_raw_demand_cycle_exact496 ..).mp
      ((OpenTail414.check_raw_K2_is_original_RootCycle496 p).mpr cycle))
  obtain ⟨w,got⟩ :=
    (plain_root_and_legacy_kids_have_a_numeric_where_witness_iff_the_exact_original_report518 children b r).mpr
      ⟨no,kids,atKids,tree,pick,writes⟩
  exact ⟨w,by simpa [checkGuardedOpenPlainReport520,known] using got⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
