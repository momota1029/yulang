import Yulang.GeneralDeclarativeI65I74G09SiblingEpoch523
import Yulang.GeneralDeclarativeI65I74G09AllCandidateModel522

set_option maxHeartbeats 40000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open ResidualScope508
open SourceSupport502 (SourceLedger502)
open WholeMerge517
open GeneralDeclarations (Declaration)
open CandidateTape485
open ObservationAlternatives473 (Positions)
open PreparedDeclarations463 (CheckedTable)
open GeneralDeclarativePriority321 (RootRecurs)

/-- An independently authorized original K2 still wins, regardless of
the sibling wire or whether its exact typed batch is already retained. -/
theorem an_actual_authorized_g05_return_cannot_be_hidden_by_a_sibling_finalization523
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : ReadActualEvents509 p) (owner : I72.Request) (ownerSlot whereIdx : Nat)
    (wire : ForestCode509) (atFileEnd : Bool) (candidate : G09OriginalReader522 s)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n) (rel : List (Fin n × Fin n))
    (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (ids : List Nat) (r : Checker408.Result)
    (Allowed : Nat → CandidateVisitKey485 n → Prop)
    (law : ∀ ord key, permit ord key = true ↔ Allowed ord key)
    (i : Fin (visible485 p).length)
    (recur : IndependentOpenReturn519 p gd pos rel coords Allowed i.val) :
    checkG09AfterOriginalSiblingPass523 read owner ownerSlot whereIdx wire atFileEnd candidate
      gd pos rel coords permit receipt ids r = false := by
  cases looked : readG09SiblingRows523 read owner ownerSlot whereIdx wire with
  | none => simp [checkG09AfterOriginalSiblingPass523,looked]
  | some rows =>
    simp only [checkG09AfterOriginalSiblingPass523,looked]
    exact g09_never_overrides_an_independently_authorized_actual_required_k2_return522
      candidate _ gd pos rel coords permit receipt ids r Allowed law i recur

/-- Every accepted ID is an actual original input match in the same
retained-state model. The diagnostic writes nothing; the model used
here already includes any earlier allowed sibling writes. -/
theorem every_id_of_the_sibling_finalized_g09_report_has_actual_input_meaning_in_one_fit523
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : ReadActualEvents509 p) (owner : I72.Request) (ownerSlot whereIdx : Nat)
    (wire : ForestCode509) (atFileEnd : Bool) (candidate : G09OriginalReader522 s)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n) (rel : List (Fin n × Fin n))
    (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (ids : List Nat) (r : Checker408.Result)
    (accepted : checkG09AfterOriginalSiblingPass523 read owner ownerSlot whereIdx wire atFileEnd candidate
      gd pos rel coords permit receipt ids r = true) :
    r.writes = [] ∧ ∀ m : I72.Model, FitsFull p.state m →
      ∀ id ∈ ids, ∃ (i raw : Nat) (d : Declaration) (a : Assessment522 s i raw d),
        OriginalRosterCell485 p i (raw,d) ∧ d.id = id ∧ G09CandidateMeaning522 a m := by
  obtain ⟨_,_,_,_,t,_,exactReport⟩ :=
    successful_g09_with_a_replayed_sibling_pass_requires_its_independent_exact_source_and_no_change523
      read owner ownerSlot whereIdx wire atFileEnd candidate gd pos rel coords permit receipt ids r accepted
  have ok := (stable_ambiguity_acceptance_is_exact_for_the_frozen_local_G09_judgment522 ..).mpr exactReport
  exact ⟨exactReport.2.2.2.2.2.2.2.2,
    all_claimed_distinct_candidates_fit_the_same_old_model_without_requiring_any_postwrite_model522
      t .stableFileEnd (gateOpenRoster519 p gd pos rel coords permit receipt) ids r ok⟩

/-- The original signed gate is used as an independently checked
input, not a substitute for the proof of a no-change sibling pass. -/
theorem no_change_sibling_evidence_and_original_candidate_reads_suffice_without_output_writes523
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : ReadActualEvents509 p) (owner : I72.Request) (ownerSlot whereIdx : Nat)
    (rows : List (RetainedEquation p.state.base))
    (source : OriginalG09SiblingRows523 read owner ownerSlot whereIdx rows)
    (quiet : PhysicalBatchAlreadyRetained523 p rows)
    (candidate : G09OriginalReader522 s) (t : G09Roster522 s 0 (visible485 p))
    (complete : EveryOriginalG09CellRead522 candidate t)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n) (rel : List (Fin n × Fin n))
    (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (Allowed : Nat → CandidateVisitKey485 n → Prop)
    (law : ∀ ord key, permit ord key = true ↔ Allowed ord key) {bits}
    (seen : readOpenSignedRoster519 p gd pos rel coords permit receipt = some bits)
    (safe : ¬ RootRecurs p.old.state.core.current.ordinary p.old.root.demand)
    (settled : t.waiting = false)
    (no : ∀ i : Fin (visible485 p).length, ¬ IndependentOpenReturn519 p gd pos rel coords Allowed i.val)
    (many : ∃ a b, a ∈ t.matchIds ∧ b ∈ t.matchIds ∧ a ≠ b) :
    ∃ wire, checkG09AfterOriginalSiblingPass523 read owner ownerSlot whereIdx wire true candidate
      gd pos rel coords permit receipt t.canonicalIds X6Ambiguous417.report417 = true := by
  have gate := (the_verified_signed_ambiguity_gate_is_safe_iff_no_actual_candidate_has_an_authorized_return522
    t gd pos rel coords permit receipt Allowed law seen).mpr no
  apply (each_independent_replayed_sibling_slice_and_exact_candidate_report_has_a_valid_finite_wire523 ..).mpr
  exact ⟨rfl,rows,source,quiet,t,complete,rfl,safe,gate,settled,
    (distinct_two_ids_are_exactly_the_threshold_for_nonduplicated_ambiguity522 t.matchIds).mpr many,rfl,rfl,rfl,rfl⟩

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
