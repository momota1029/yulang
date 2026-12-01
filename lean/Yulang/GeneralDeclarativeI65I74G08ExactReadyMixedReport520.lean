import Yulang.GeneralDeclarativeI65I74G08GuardedGateComparison520
import Yulang.GeneralDeclarativeI65I74G08GuardedReadyInputMeaning520
import Yulang.GeneralDeclarativeI65I74G08GuardedOriginalModels520

set_option maxHeartbeats 40000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeHead320 (Equation)
open CandidateTape485
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open TypedRootSafety482 (AllRootSafe)
open LiteralVisits473 (GuardedObservationInput)
open ResidualScope508 (ReadActualEvents509 ForestCode509 BuiltForest509 OriginalForestAddressed509)
open GeneralDeclarativeWitnessTree349 (dictionaryTree)

structure LiteralReadyMixedReport520 {p : FullProblem} (s : SourceLedger502 p)
    (wire : OriginalAssessmentInput520 p (PlainSourceRows518 s)) (children : ReadActualEvents509 p)
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (Authorized : Nat → CandidateVisitKey485 n → Prop) (report : Checker408.Result) where
  rawSafe : ¬ GeneralDeclarativePriority321.RootRecurs p.old.state.core.current.ordinary p.old.root.demand
  returnsAbsent : ∀ i : Fin (visible485 p).length, ¬ IndependentOpenReturn519 p gd pos rel coords Authorized i.val
  tape : GuardedG08Roster520 s (PlainSourceRows518 s) 0 (visible485 p)
  cells : ReadyOriginalInputTape520 wire tape
  settled : tape.summary.waiting = false
  selected : SelectedG08Cell518 p (PlainSourceRows518 s)
  only : tape.summary.positives = [selected]
  positive : PlainCandidateAtOriginalSlot518 p (PlainSourceRows518 s) selected.raw selected.decl
  plain : selected.evidence = .wholePlain positive
  body : LiteralG08Body518 p.old.state p.old.root
  originalBody : body.frame = positive.frame
  childrenAtBody : BuiltForest509 p body.kids
  originalKids : OriginalForestAddressed509 children childrenAtBody.2
  dictionary : report.tree = dictionaryTree (literalPlainRootDictionary518 body childrenAtBody)
  verdict : report.verdict = .selected (literalPlainRootDictionary518 body childrenAtBody)
  writes : report.writes = literalPlainRootWrites518 body childrenAtBody

/-- No root/candidate guard may be inferred from a successful body
lookup. The old gate is recovered from the full signed receipt and
all model-independent witness slots remain separately named. -/
theorem any_accepted_ready_mixed_report_has_its_independent_original_witness520
    {p : FullProblem} (s : SourceLedger502 p)
    (wire : OriginalAssessmentInput520 p (PlainSourceRows518 s)) (children : ReadActualEvents509 p)
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (allow : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (Authorized : Nat → CandidateVisitKey485 n → Prop)
    (lawful : ∀ o k, allow o k = true ↔ Authorized o k)
    (report : Checker408.Result) (f : ForestCode509)
    (passed : checkReadyGuardedPlainReport520 s wire children gd pos rel coords allow receipt report f = true) :
    Nonempty (LiteralReadyMixedReport520 s wire children gd pos rel coords Authorized report) := by
  obtain ⟨selected,body,kids,elected,addresses,tree,picked,writes,_allPostfits⟩ :=
    each_checked_guarded_mixed_report_reads_the_same_literal_children_and_write_semantics_in_all_postfits520
      s (requireOriginalLowersBeforeNewRivals520 s wire) children gd pos rel coords allow receipt report f passed
  obtain ⟨⟨t,readSlots,select⟩,noReturn,positive,plain,exact,_⟩ :=
    the_checked_mixed_body_retains_its_original_winner_and_every_read_original_slot520
      s _ gd pos rel coords allow receipt Authorized lawful elected
  have readTape := (complete_guarded_tape_roundtrips_iff_every_actual_slot_reads_back520 ..).mpr readSlots
  have zipped := (the_exact_zipped_original_input_tape_is_equivalent_to_the_ready_full_read520 wire t).mp readTape
  obtain ⟨raw,_safe,settled,only⟩ :=
    (the_guarded_summary_selects_exactly_one_actual_positive_after_raw_and_signed_safety520 ..).mp select
  exact ⟨⟨raw,noReturn,t,zipped,settled,selected,only,positive,plain,body,exact,kids,addresses,tree,picked,writes⟩⟩

theorem independent_original_inputs_and_where_forest_construct_the_full_ready_mixed_report520
    {p : FullProblem} (s : SourceLedger502 p)
    (wire : OriginalAssessmentInput520 p (PlainSourceRows518 s)) (children : ReadActualEvents509 p)
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (allow : Nat → CandidateVisitKey485 n → Bool)
    (Authorized : Nat → CandidateVisitKey485 n → Prop)
    (lawful : ∀ o k, allow o k = true ↔ Authorized o k)
    (nonempty : coords ≠ [])
    (safe : AllRootSafe p.old.state.core pos (p.old.root.demand.arguments.map (·.lower)) coords)
    (guards : ∀ j ∈ coords, GuardedObservationInput p.old.state.core pos rel j)
    (starts : ∀ i : Fin (visible485 p).length, ∀ a j, coords[a]? = some j →
      Nonempty (OriginalOpenStart519 p gd pos i.val a j))
    (report : Checker408.Result)
    (source : LiteralReadyMixedReport520 s wire children gd pos rel coords Authorized report) :
    ∃ receipt f, produceOpenSignedReceipt519 p gd pos rel allow = some (coords,receipt) ∧
      checkReadyGuardedPlainReport520 s wire children gd pos rel coords allow receipt report f = true := by
  obtain ⟨receipt,bits,produced,signs⟩ :=
    independent_open_source_starts_and_guarded_roots_supply_a_full_pre_election_receipt519
      p gd pos rel coords allow nonempty safe guards starts
  have exact := the_open_signed_roster_is_exact_for_every_independent_original_return519
    p gd pos rel coords allow receipt Authorized lawful signs
  have gate := absence_of_independent_returns_yields_the_unchanged_all_safe_gate_on_the_complete_order520
    source.tape exact source.returnsAbsent
  have select := (the_guarded_summary_selects_exactly_one_actual_positive_after_raw_and_signed_safety520
    source.tape.summary (gateOpenRoster519 p gd pos rel coords allow receipt) source.selected).mpr
    ⟨source.rawSafe,by simp [gateOpenRoster519,signs,gate],source.settled,source.only⟩
  have tape := (the_exact_zipped_original_input_tape_is_equivalent_to_the_ready_full_read520 wire source.tape).mpr
    source.cells
  have body : readElectedPlainBody518 source.selected = some source.body := by
    have replay := each_genuine_body_replays_the_old_typed_atlas_without_an_output_witness518 source.body
    simp [readElectedPlainBody518,source.plain,←source.originalBody,replay]
  have joined : readGuardedOpenPlainBody520 s (requireOriginalLowersBeforeNewRivals520 s wire)
      gd pos rel coords allow receipt = some (source.selected,source.body) := by
    simp [readGuardedOpenPlainBody520,tape,show electGuardedOpenRoster520 source.tape gd pos rel coords allow receipt =
      some source.selected from select,body]
  obtain ⟨f,pass⟩ := every_original_mixed_forest_and_exact_written_report_has_a_numeric_report_witness520
    s (requireOriginalLowersBeforeNewRivals520 s wire) children gd pos rel coords allow receipt report joined
      source.childrenAtBody source.originalKids source.dictionary source.verdict source.writes
  exact ⟨receipt,f,produced,pass⟩

theorem ready_mixed_report_is_exactly_the_independent_source_judgment_on_the_checked_geometry520
    {p : FullProblem} (s : SourceLedger502 p)
    (wire : OriginalAssessmentInput520 p (PlainSourceRows518 s)) (children : ReadActualEvents509 p)
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (allow : Nat → CandidateVisitKey485 n → Bool)
    (Authorized : Nat → CandidateVisitKey485 n → Prop)
    (lawful : ∀ o k, allow o k = true ↔ Authorized o k)
    (nonempty : coords ≠ [])
    (safe : AllRootSafe p.old.state.core pos (p.old.root.demand.arguments.map (·.lower)) coords)
    (guards : ∀ j ∈ coords, GuardedObservationInput p.old.state.core pos rel j)
    (starts : ∀ i : Fin (visible485 p).length, ∀ a j, coords[a]? = some j →
      Nonempty (OriginalOpenStart519 p gd pos i.val a j))
    (report : Checker408.Result) :
    (∃ receipt f, produceOpenSignedReceipt519 p gd pos rel allow = some (coords,receipt) ∧
      checkReadyGuardedPlainReport520 s wire children gd pos rel coords allow receipt report f = true) ↔
      Nonempty (LiteralReadyMixedReport520 s wire children gd pos rel coords Authorized report) := by
  constructor
  · rintro ⟨receipt,f,_,pass⟩
    exact any_accepted_ready_mixed_report_has_its_independent_original_witness520
      s wire children gd pos rel coords allow receipt Authorized lawful report f pass
  · rintro ⟨source⟩
    exact independent_original_inputs_and_where_forest_construct_the_full_ready_mixed_report520
      s wire children gd pos rel coords allow Authorized lawful nonempty safe guards starts report source

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
