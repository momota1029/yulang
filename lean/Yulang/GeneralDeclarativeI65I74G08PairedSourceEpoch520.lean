import Yulang.GeneralDeclarativeI65I74G08ExactPairedSourceReport520

set_option maxHeartbeats 29000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CandidateTape485
open GeneralDeclarations (Declaration)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open ResidualScope508 (ReadActualEvents509 appendExactRows509)

theorem the_independent_paired_report_has_its_literal_head_and_only_its_own_original_cell_in_all_old_fits520
    {p : FullProblem} {s : SourceLedger502 p}
    {ask : ExplicitOriginalRivalRequests520 p (PlainSourceRows518 s)} {read : ReadActualEvents509 p}
    {n : Nat} {gd : CheckedTable p.old.state.core.current} {pos : Positions n}
    {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    {Allowed : Nat → CandidateVisitKey485 n → Prop} {report : Checker408.Result}
    (original : LiteralReadyPairedReport520 s ask read gd pos rel coords Allowed report)
    (m : I72.Model) (fit : Fits p.old.state m) :
    (∀ i : Fin p.old.root.demand.arguments.length, PlainArgumentModelEvidence518 original.body.frame m i.val) ∧
    (∀ i ord d, OriginalRosterCell485 p i (ord,d) → i ≠ original.chosen.visible →
      NoSupportedOriginalNamedCandidate520 p d ord) := by
  constructor
  · exact original.exactFrame.symm ▸
      all_arguments_of_the_admitted_plain_candidate_have_original_head_meaning_together518
        original.plain.completeHead m fit
  · intro i ord d cell other
    have selected := (the_guarded_summary_selects_exactly_one_actual_positive_after_raw_and_signed_safety520
      original.roster.summary (some (.allSafe original.roster.summary.raw)) original.chosen).mpr
      ⟨original.rawSafe,rfl,original.allSettled,original.one⟩
    exact the_ready_paired_winner_excludes_all_other_actual_named_or_plain_candidates_in_every_old_fit520
      original.roster _ original.chosen selected i ord d cell other m fit

/-- The report itself is an original syntactic selection and write
trace. It does not constrain the prewrite target to the eventual
result. Model obligations for those exact rows belong to postfits. -/
theorem the_source_level_paired_report_proves_only_its_literal_rows_in_postfits_and_preserves_the_old_fits520
    {p : FullProblem} {s : SourceLedger502 p}
    {ask : ExplicitOriginalRivalRequests520 p (PlainSourceRows518 s)} {read : ReadActualEvents509 p}
    {n : Nat} {gd : CheckedTable p.old.state.core.current} {pos : Positions n}
    {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    {Allowed : Nat → CandidateVisitKey485 n → Prop} {report : Checker408.Result}
    (original : LiteralReadyPairedReport520 s ask read gd pos rel coords Allowed report)
    (m : I72.Model)
    (fit : FitsFull (appendExactRows509 p (literalPlainRootRows518 original.body original.whereForest)).state m) :
    FitsFull p.state m ∧
    (∀ i : Fin p.old.root.demand.arguments.length, PlainArgumentModelEvidence518 original.body.frame m i.val) ∧
    (∀ i ord d, OriginalRosterCell485 p i (ord,d) → i ≠ original.chosen.visible →
      NoSupportedOriginalNamedCandidate520 p d ord) ∧
    (∀ row ∈ literalPlainRootRows518 original.body original.whereForest, row.Means m) := by
  obtain ⟨prior,rows⟩ :=
    every_original_write_of_this_plain_root_report_means_its_same_target_in_all_postfits518
      original.body original.whereForest m fit
  obtain ⟨head,unique⟩ :=
    the_independent_paired_report_has_its_literal_head_and_only_its_own_original_cell_in_all_old_fits520
      original m prior.1
  exact ⟨prior,head,unique,rows⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
