import Yulang.GeneralDeclarativeI65I74G08IndependentPairedTape520

set_option maxHeartbeats 46000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CandidateTape485
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open TypedRootSafety482 (AllRootSafe)
open LiteralVisits473 (GuardedObservationInput)
open ResidualScope508 (ReadActualEvents509 ForestCode509 BuiltForest509 OriginalForestAddressed509)
open GeneralDeclarativeWitnessTree349 (dictionaryTree)

structure LiteralReadyPairedReport520 {p : FullProblem} (s : SourceLedger502 p)
    (ask : ExplicitOriginalRivalRequests520 p (PlainSourceRows518 s)) (children : ReadActualEvents509 p)
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (Authorized : Nat → CandidateVisitKey485 n → Prop) (report : Checker408.Result) where
  rawSafe : ¬ GeneralDeclarativePriority321.RootRecurs p.old.state.core.current.ordinary p.old.root.demand
  signedSafe : ∀ i : Fin (visible485 p).length, ¬ IndependentOpenReturn519 p gd pos rel coords Authorized i.val
  roster : ReadyPairedRoster520 s (PlainSourceRows518 s) 0 (visible485 p)
  exactInput : IndependentlySuppliedPairedTape520 ask roster
  allSettled : roster.summary.waiting = false
  chosen : SelectedG08Cell518 p (PlainSourceRows518 s)
  one : roster.summary.positives = [chosen]
  plain : PlainCandidateAtOriginalSlot518 p (PlainSourceRows518 s) chosen.raw chosen.decl
  exactHead : chosen.evidence = .wholePlain plain
  body : LiteralG08Body518 p.old.state p.old.root
  exactFrame : body.frame = plain.frame
  whereForest : BuiltForest509 p body.kids
  exactChildren : OriginalForestAddressed509 children whereForest.2
  exactTree : report.tree = dictionaryTree (literalPlainRootDictionary518 body whereForest)
  verdict : report.verdict = .selected (literalPlainRootDictionary518 body whereForest)
  writes : report.writes = literalPlainRootWrites518 body whereForest

theorem acceptance_of_the_ready_paired_full_report_recovers_its_independent_source_derivation520
    {p : FullProblem} (s : SourceLedger502 p)
    (ask : ExplicitOriginalRivalRequests520 p (PlainSourceRows518 s)) (children : ReadActualEvents509 p)
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (allow : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (Authorized : Nat → CandidateVisitKey485 n → Prop) (law : ∀ o k, allow o k = true ↔ Authorized o k)
    (r : Checker408.Result) (f : ForestCode509)
    (yes : checkReadyPairedPlainReport520 s ask children gd pos rel coords allow receipt r f = true) :
    Nonempty (LiteralReadyPairedReport520 s ask children gd pos rel coords Authorized r) := by
  cases parsed : readReadyPairedPlainBody520 s ask gd pos rel coords allow receipt with
  | none => simp [checkReadyPairedPlainReport520,parsed] at yes
  | some pair =>
    obtain ⟨c,b⟩ := pair
    obtain ⟨_,kids,kept,tree,verdict,writes⟩ :=
      (plain_root_and_legacy_kids_have_a_numeric_where_witness_iff_the_exact_original_report518 children b r).mp
        ⟨f,by simpa [checkReadyPairedPlainReport520,parsed] using yes⟩
    obtain ⟨t,read,more⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨pick,selected,last⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨body,part,exact⟩ := Option.bind_eq_some_iff.mp last
    rcases Prod.mk.inj (Option.some.inj exact) with ⟨rfl,rfl⟩
    obtain ⟨raw,_,settled,only⟩ :=
      (the_guarded_summary_selects_exactly_one_actual_positive_after_raw_and_signed_safety520 ..).mp selected
    obtain ⟨a,plain,frame,_,_,_⟩ :=
      after_election_B6_read_does_not_replace_any_literal_source_frame_or_where_address518 _ _ part
    refine ⟨⟨raw,?_,t,a_computed_paired_tape_is_independently_supplied_at_every_actual_source_cell520 ask t read,
      settled,_,only,a,plain,_,frame,kids,kept,tree,verdict,writes⟩⟩
    intro i returns
    rw [an_independently_authorized_signed_return_still_blocks_every_ready_paired_election520
      t gd pos rel coords allow receipt Authorized law i returns] at selected
    cases selected

theorem an_independent_ready_paired_source_report_constructs_its_signed_and_where_receipts520
    {p : FullProblem} (s : SourceLedger502 p)
    (ask : ExplicitOriginalRivalRequests520 p (PlainSourceRows518 s)) (children : ReadActualEvents509 p)
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (allow : Nat → CandidateVisitKey485 n → Bool)
    (Authorized : Nat → CandidateVisitKey485 n → Prop) (law : ∀ o k, allow o k = true ↔ Authorized o k)
    (nonempty : coords ≠ [])
    (safe : AllRootSafe p.old.state.core pos (p.old.root.demand.arguments.map (·.lower)) coords)
    (guards : ∀ j ∈ coords, GuardedObservationInput p.old.state.core pos rel j)
    (starts : ∀ i : Fin (visible485 p).length, ∀ a j, coords[a]? = some j →
      Nonempty (OriginalOpenStart519 p gd pos i.val a j))
    (r : Checker408.Result) (source : LiteralReadyPairedReport520 s ask children gd pos rel coords Authorized r) :
    ∃ receipt f, produceOpenSignedReceipt519 p gd pos rel allow = some (coords,receipt) ∧
      checkReadyPairedPlainReport520 s ask children gd pos rel coords allow receipt r f = true := by
  obtain ⟨receipt,bits,made,signs⟩ :=
    independent_open_source_starts_and_guarded_roots_supply_a_full_pre_election_receipt519
      p gd pos rel coords allow nonempty safe guards starts
  obtain ⟨t,checked,summary⟩ :=
    an_independently_certified_full_paired_tape_replays_with_exactly_the_same_election_summary520
      ask source.roster source.exactInput
  have exact := the_open_signed_roster_is_exact_for_every_independent_original_return519
    p gd pos rel coords allow receipt Authorized law signs
  have gate : gate485 bits = .allSafe source.roster.summary.raw := by
    apply (safe_before_election_means_every_exact_slot_has_negative_result485 ..).mpr
    refine ⟨independently_signed_bits_have_the_same_raw_order_as_the_paired_assessment_tape520 source.roster exact,?_⟩
    intro o trueVisit
    obtain ⟨j,there⟩ := List.getElem?_of_mem trueVisit
    have bound : j < (visible485 p).length := exact.1 ▸ (List.getElem?_eq_some_iff.mp there).1
    obtain ⟨ord,decl,flag,seat,atJ,cause⟩ := exact.2 ⟨j,bound⟩
    exact source.signedSafe ⟨j,bound⟩ (cause.mp (congrArg Prod.snd (Option.some.inj (atJ.symm.trans there))))
  have elect : electReadyPairedRoster520 t gd pos rel coords allow receipt = some source.chosen := by
    unfold electReadyPairedRoster520
    rw [summary]
    apply (the_guarded_summary_selects_exactly_one_actual_positive_after_raw_and_signed_safety520 ..).mpr
    exact ⟨source.rawSafe,by simp [gateOpenRoster519,signs,gate],source.allSettled,source.one⟩
  have body : readElectedPlainBody518 source.chosen = some source.body := by
    have actual := each_genuine_body_replays_the_old_typed_atlas_without_an_output_witness518 source.body
    simp [readElectedPlainBody518,source.exactHead,←source.exactFrame,actual]
  have selected : readReadyPairedPlainBody520 s ask gd pos rel coords allow receipt =
      some (source.chosen,source.body) := by simp [readReadyPairedPlainBody520,checked,elect,body]
  have safe' : ¬RootCycle p.old.state p.old.root := fun cycle => source.rawSafe
    ((OpenTail414.check_raw_demand_cycle_exact496 ..).mp ((OpenTail414.check_raw_K2_is_original_RootCycle496 p).mpr cycle))
  obtain ⟨code,passes⟩ :=
    (plain_root_and_legacy_kids_have_a_numeric_where_witness_iff_the_exact_original_report518 children source.body r).mpr
      ⟨safe',source.whereForest,source.exactChildren,source.exactTree,source.verdict,source.writes⟩
  exact ⟨receipt,code,made,by simp [checkReadyPairedPlainReport520,selected,passes]⟩

theorem the_ready_paired_checker_has_exactly_the_original_literal_source_report_on_checked_geometry520
    {p : FullProblem} (s : SourceLedger502 p)
    (ask : ExplicitOriginalRivalRequests520 p (PlainSourceRows518 s)) (children : ReadActualEvents509 p)
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (allow : Nat → CandidateVisitKey485 n → Bool)
    (Authorized : Nat → CandidateVisitKey485 n → Prop) (law : ∀ o k, allow o k = true ↔ Authorized o k)
    (nonempty : coords ≠ [])
    (safe : AllRootSafe p.old.state.core pos (p.old.root.demand.arguments.map (·.lower)) coords)
    (guards : ∀ j ∈ coords, GuardedObservationInput p.old.state.core pos rel j)
    (starts : ∀ i : Fin (visible485 p).length, ∀ a j, coords[a]? = some j →
      Nonempty (OriginalOpenStart519 p gd pos i.val a j))
    (r : Checker408.Result) :
    (∃ receipt f, produceOpenSignedReceipt519 p gd pos rel allow = some (coords,receipt) ∧
      checkReadyPairedPlainReport520 s ask children gd pos rel coords allow receipt r f = true) ↔
      Nonempty (LiteralReadyPairedReport520 s ask children gd pos rel coords Authorized r) := by
  constructor
  · rintro ⟨receipt,fc,_,passed⟩
    exact acceptance_of_the_ready_paired_full_report_recovers_its_independent_source_derivation520
      s ask children gd pos rel coords allow receipt Authorized law r fc passed
  · rintro ⟨fromSource⟩
    exact an_independent_ready_paired_source_report_constructs_its_signed_and_where_receipts520
      s ask children gd pos rel coords allow Authorized law nonempty safe guards starts r fromSource

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
