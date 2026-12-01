import Yulang.GeneralDeclarativeI65I74OriginalSourceLedgerProducer562

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open RetainedFull445 (FullProblem)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeOrigins321 (restriction backed_iff Available)

/-- The old numeric owner slot cannot make another issuer complete:
the positive completion on this stage is for the exact same original
request, role and declaration. A mark may complete another output
of that one issuer, but not any unrelated output. -/
theorem original_output_is_done_iff_the_same_original_issuer_has_a_mark562
    {p : FullProblem} (stage : OriginalFiniteSourceStage561 p)
    (out : OutputEquationEvent561 p) (atOutput : out ∈ stage.outputs) :
    (originalStageLedger562 stage).done out.owner ↔
      ∃ mark ∈ stage.completionMarks, mark.issuerMark = out.issuerMark := by
  let correspondence := original_stage_slots_and_origins_are_exact562 stage
  rw [correspondence.2.2.2.1]
  constructor
  · rintro ⟨mark,there,same⟩
    have actual : stage.outputs[mark.which] ∈ stage.outputs := List.getElem_mem ..
    have original := stage.ownerCoherent stage.outputs[mark.which] actual out atOutput same
    exact ⟨mark,there,original.2⟩
  · rintro ⟨mark,there,same⟩
    exact ⟨mark,there,congrArg OriginalIssuer561.owner same⟩

/-- A raw equation is usable as input only via an authored occurrence or
an output with the actual completion of its own issuer. The same value
may have independent provenance, so this is not row-based exclusion. -/
theorem original_stage_backed_row_iff_actual_authored_or_completed_origin562
    {p : FullProblem} (stage : OriginalFiniteSourceStage561 p) (row : Equation) :
    row ∈ (restriction (originalStageLedger562 stage).backed).equations ↔
      (∃ a ∈ stage.authors, a.row = row) ∨
      (∃ out ∈ stage.outputs, out.row = row ∧
        ∃ mark ∈ stage.completionMarks, mark.issuerMark = out.issuerMark) := by
  let correspondence := original_stage_slots_and_origins_are_exact562 stage
  rw [backed_iff]
  constructor
  · rintro ⟨_,why,available⟩
    cases available with
    | source => exact .inl ((correspondence.2.2.2.2.1 row).mp why)
    | completed done =>
      obtain ⟨out,whereFrom,same,owner⟩ := (correspondence.2.2.2.2.2.1 _ _).mp why
      exact .inr ⟨out,whereFrom,same,
        (original_output_is_done_iff_the_same_original_issuer_has_a_mark562 stage out whereFrom).mp
          (owner.symm ▸ done)⟩
  · rintro (authored | ⟨out,whereFrom,same,complete⟩)
    · exact ⟨.source,(correspondence.2.2.2.2.1 row).mpr authored,.source⟩
    · exact ⟨.output out.owner,(correspondence.2.2.2.2.2.1 row out.owner).mpr ⟨out,whereFrom,same,rfl⟩,
        .completed ((original_output_is_done_iff_the_same_original_issuer_has_a_mark562 stage out whereFrom).mpr complete)⟩

/-- Two equal equation payloads from different issuers are not proof of
completion. A pending output remains a literal ordinary row regardless
of its availability as authorized evidence. -/
theorem a_pending_output_stays_in_the_original_raw_snapshot562
    {p : FullProblem} (stage : OriginalFiniteSourceStage561 p)
    (out : OutputEquationEvent561 p) (atOutput : out ∈ stage.outputs)
    (pending : ∀ mark ∈ stage.completionMarks, mark.issuerMark ≠ out.issuerMark) :
    p.old.state.core.current.ordinary.equations[out.rawOrdinal]? = some out.row ∧
      ¬ (originalStageLedger562 stage).done out.owner := by
  refine ⟨out.atRaw,?_⟩
  intro done
  obtain ⟨mark,there,same⟩ :=
    (original_output_is_done_iff_the_same_original_issuer_has_a_mark562 stage out atOutput).mp done
  exact pending mark there same

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
