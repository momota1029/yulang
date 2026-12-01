import Yulang.GeneralDeclarativeI65I74G21ReadPayloadFromOlderAndCurrent549

namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State Model Fits)

def prepareOlderOriginNoPayloadTable (s : State) (seed : Model)
    (decls : OlderBindingDeclarations) (old : AuthoredAssignment541)
    (oldRows : Nat → Option ResolvedEffectTree)
    (prov : OlderBindingProvenance decls old seed.assignment)
    (rowOK : OlderResolvedRowFrame oldRows old) (oldDepth currentDepth : Nat) :
    Option (PreparedBalancedLocalCapture s seed) :=
  prepareBalancedLocalCapture s seed
    (olderOriginEvidenceNoPayloadTable seed decls old oldRows prov rowOK oldDepth currentDepth)

def materializeOlderOriginNoPayloadTable (s : State) (seed : Model)
    (decls : OlderBindingDeclarations) (old : AuthoredAssignment541)
    (oldRows : Nat → Option ResolvedEffectTree)
    (prov : OlderBindingProvenance decls old seed.assignment)
    (rowOK : OlderResolvedRowFrame oldRows old)
    (oldDepth currentDepth queryDepth : Nat) (q : SourceQuery) : Option Model := do
  let p ← prepareOlderOriginNoPayloadTable s seed decls old oldRows prov rowOK oldDepth currentDepth
  materializePreparedLocalCapture p.frame queryDepth q

theorem the_older_binding_source_yields_the_three_real_original_verdicts_when_resolved
    {s : State} {seed : Model} {decls : OlderBindingDeclarations} {old : AuthoredAssignment541}
    {oldRows : Nat → Option ResolvedEffectTree} {prov : OlderBindingProvenance decls old seed.assignment}
    {rowOK : OlderResolvedRowFrame oldRows old} {od nd d : Nat} {q : SourceQuery}
    {p : PreparedBalancedLocalCapture s seed}
    (built : prepareOlderOriginNoPayloadTable s seed decls old oldRows prov rowOK od nd = some p)
    (kept : Fits (retainedValueSeedFrame543 (withWrittenViews s p.views) p.frame.kept) seed)
    (exact : p.frame.groundCheck d ≠ .unknown) :
    HasExactOriginalAnswer s seed q
      (answerOlderOriginWithoutPayloadTables s seed decls old oldRows prov rowOK od nd d q) := by
  change HasExactOriginalAnswer s seed q
    ((prepareOlderOriginNoPayloadTable s seed decls old oldRows prov rowOK od nd).bind
      (fun p => answerBalancedLocalCapture p d q))
  rw [built]
  exact the_balanced_local_certificates_answer_the_original_source_without_a_separate_table p d q kept exact

theorem every_old_origin_refutation_produces_an_executable_original_candidate_without_a_support_table
    {s : State} {seed : Model} {decls : OlderBindingDeclarations} {old : AuthoredAssignment541}
    {oldRows : Nat → Option ResolvedEffectTree} {prov : OlderBindingProvenance decls old seed.assignment}
    {rowOK : OlderResolvedRowFrame oldRows old} {od nd d : Nat} {q : SourceQuery}
    (refuted : answerOlderOriginWithoutPayloadTables s seed decls old oldRows prov rowOK od nd d q = some .refuted) :
    ∃ (p : PreparedBalancedLocalCapture s seed) (m : Model),
      prepareOlderOriginNoPayloadTable s seed decls old oldRows prov rowOK od nd = some p ∧
      materializePreparedLocalCapture p.frame d q = some m ∧
      materializeOlderOriginNoPayloadTable s seed decls old oldRows prov rowOK od nd d q = some m := by
  change ((prepareOlderOriginNoPayloadTable s seed decls old oldRows prov rowOK od nd).bind
      (fun p => answerBalancedLocalCapture p d q)) = some .refuted at refuted
  obtain ⟨p,built,verdict⟩ := Option.bind_eq_some_iff.mp refuted
  obtain ⟨m,made⟩ := a_refuted_prepared_local_capture_can_materialize_a_concrete_candidate p.frame d q verdict
  refine ⟨p,m,built,made,?_⟩
  unfold materializeOlderOriginNoPayloadTable
  rw [built]
  exact made

theorem every_materialized_old_origin_counterfit_retains_the_original_source_values_and_native_syntax
    {s : State} {seed m : Model} {decls : OlderBindingDeclarations} {old : AuthoredAssignment541}
    {oldRows : Nat → Option ResolvedEffectTree} {prov : OlderBindingProvenance decls old seed.assignment}
    {rowOK : OlderResolvedRowFrame oldRows old} {od nd d : Nat} {q : SourceQuery}
    {p : PreparedBalancedLocalCapture s seed}
    (prepared : prepareOlderOriginNoPayloadTable s seed decls old oldRows prov rowOK od nd = some p)
    (kept : Fits (retainedValueSeedFrame543 (withWrittenViews s p.views) p.frame.kept) seed)
    (rebuilt : materializeOlderOriginNoPayloadTable s seed decls old oldRows prov rowOK od nd d q = some m) :
    ScopedFit s seed m ∧ m.nativeSyntax = seed.nativeSyntax ∧ ¬ sourceQueryHolds q m := by
  unfold materializeOlderOriginNoPayloadTable at rebuilt
  rw [prepared] at rebuilt
  exact the_balanced_materialized_model_fits_the_source_before_any_reordering p d q kept rebuilt

end Yulang.G21OriginalKind535.FixedEffect545
