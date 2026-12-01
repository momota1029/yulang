import Yulang.GeneralDeclarativeI65I74GuardedSupplyWitness507
import Yulang.GeneralDeclarativeI65I74G05Close492

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open LiteralVisits473 (Checkpoint)
open CandidateTape485

/-- Replay the existing G05 checker with the independently verified I-103
inputs. This is an explicit opt-in adapter: no existing dispatch is changed. -/
def checkGuardedG05Demand507
    {p : FullProblem} {n : Nat} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    (s : SourceLedger502 p) (visit : VisitStage502 p gd pos rel coords) :=
  checkFlatWithDemandScopedG05Tag488 p gd pos rel coords
    (sourceVisitPermission502 visit.sourceVisits) (readCandidateReceipt502 (guardedCandidateCatalogue507 s))

theorem original_g05_checker_at_guarded_scope_retains_its_actual_reports_and_all_model_evidence507
    {p : FullProblem} {n : Nat} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    (s : SourceLedger502 p) (visit : VisitStage502 p gd pos rel coords)
    (r : G05Report487 n) (w : G05FiniteWitness487 n)
    (passed : checkGuardedG05Demand507 s visit (.inr r) (.inr w) = true) :
    w.roots.map Checkpoint.which = coords ∧
      G05ExactCandidateReport487 p gd pos rel coords (fun ord key => (ord,key) ∈ visit.sourceVisits) (GuardedLocalVerdict507 s) r ∧
      G05HasOriginalModelEvidence487 p gd pos rel coords (fun ord key => (ord,key) ∈ visit.sourceVisits) (LocalModelEvidence502 s) r :=
  verified_g05_report_has_exact_original_coordinates_and_evidence_for_all_fitting_models488
    _ (an_actual_visit_stage_supplies_exact_G05_inputs502 visit) _
    (guarded_candidate_catalogue_compiles_exactly_into_existing_G05_local_interface507 s) _
    (each_guarded_g05_local_verdict_has_its_preserved_full_model_evidence507
      (every_guarded_source_ledger_has_both_original_model_ranges507 s)) passed

theorem an_independently_guarded_g05_report_has_an_actual_order_preserving_receipt507
    {p : FullProblem} {n : Nat} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    (s : SourceLedger502 p) (visit : VisitStage502 p gd pos rel coords) (r : G05Report487 n)
    (mean : G05ExactCandidateReport487 p gd pos rel coords (fun ord key => (ord,key) ∈ visit.sourceVisits) (GuardedLocalVerdict507 s) r) :
    ∃ w : G05FiniteWitness487 n, w.roots.map Checkpoint.which = coords ∧
      checkGuardedG05Demand507 s visit (.inr r) (.inr w) = true :=
  independently_exact_g05_reports_reify_without_an_observation_order_or_arity_assumption488
    p gd pos rel coords _ _ _ _ (an_actual_visit_stage_supplies_exact_G05_inputs502 visit)
    (guarded_candidate_catalogue_compiles_exactly_into_existing_G05_local_interface507 s) r mean

theorem original_flat_output_is_identical_in_the_guarded_G05_adapter507
    {p : FullProblem} {n : Nat} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    (s : SourceLedger502 p) (visit : VisitStage502 p gd pos rel coords)
    (r : Flat481.FlatReport) (w : Flat481.FlatWitness) :
    checkGuardedG05Demand507 s visit (.inl r) (.inl w) = Flat481.check_full_flat p r w := by
  cases coords <;> rfl

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
