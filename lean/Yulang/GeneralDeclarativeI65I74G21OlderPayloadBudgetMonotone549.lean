import Yulang.GeneralDeclarativeI65I74G21MaterializeFromOlderOrigins549
import Yulang.GeneralDeclarativeI65I74G21ExactVisiblePreparation549

namespace Yulang.G21OriginalKind535.FixedEffect545
open Core.PresenceGeneration (TyTerm)
open GeneralDeclarativeI65 (State Model)

theorem reading_the_same_older_binding_at_a_larger_payload_budget_returns_the_identical_binding
    (old : AuthoredAssignment541) (rows : Nat → Option ResolvedEffectTree) (d e : Nat)
    (more : d ≤ e) (t : TyTerm Nat) (b : ResolvedArrowBinding)
    (read : readOlderResolvedArrow (finiteCodesFromActualValues d old) rows t = some b) :
    readOlderResolvedArrow (finiteCodesFromActualValues e old) rows t = some b := by
  cases t with
  | arrow a r c s =>
    unfold readOlderResolvedArrow at read ⊢
    obtain ⟨i,hi,rest₁⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨o,ho,rest₂⟩ := Option.bind_eq_some_iff.mp rest₁
    obtain ⟨l,hl,rest₃⟩ := Option.bind_eq_some_iff.mp rest₂
    obtain ⟨u,hu,done⟩ := Option.bind_eq_some_iff.mp rest₃
    cases Option.some.inj done
    have newi := a_written_endpoint_read_from_unchanged_values_cannot_be_invalidated_by_more_depth d e more old a i hi
    have newo := a_written_endpoint_read_from_unchanged_values_cannot_be_invalidated_by_more_depth d e more old c o ho
    simp [newi,newo,hl,hu]
  | _ => cases read

theorem raising_the_two_payload_budgets_preserves_a_previously_certified_written_pair
    (seed : Model) (decls : OlderBindingDeclarations) (old : AuthoredAssignment541)
    (rows : Nat → Option ResolvedEffectTree)
    (prov : OlderBindingProvenance decls old seed.assignment) (rOK : OlderResolvedRowFrame rows old)
    (d nd e ne : Nat) (older : d ≤ e) (current : nd ≤ ne) (k : CapturedArrow)
    (had : ∃ w, olderOriginEvidenceNoPayloadTable seed decls old rows prov rOK d nd k = some w) :
    ∃ w, olderOriginEvidenceNoPayloadTable seed decls old rows prov rOK e ne k = some w := by
  unfold olderOriginEvidenceNoPayloadTable at had ⊢
  rw [offering_resolved_syntax_yields_evidence_exactly_for_the_matching_closed_binding] at had ⊢
  obtain ⟨b,found,ok⟩ := had
  refine ⟨b,?_,?_,?_,ok.inputClosed,ok.outputClosed⟩
  · unfold bindingFromOlderOrigin at found ⊢
    obtain ⟨t,selected,read⟩ := Option.bind_eq_some_iff.mp found
    exact Option.bind_eq_some_iff.mpr ⟨t,selected,
      reading_the_same_older_binding_at_a_larger_payload_budget_returns_the_identical_binding
        old rows d e older t b read⟩
  · exact a_written_endpoint_read_from_unchanged_values_cannot_be_invalidated_by_more_depth
      nd ne current seed.assignment k.domain b.inputType ok.readInput
  · exact a_written_endpoint_read_from_unchanged_values_cannot_be_invalidated_by_more_depth
      nd ne current seed.assignment k.codomain b.outputType ok.readOutput

theorem once_the_same_original_source_can_be_prepared_a_larger_payload_depth_cannot_make_it_unreadable
    (s : State) (seed : Model) (decls : OlderBindingDeclarations) (old : AuthoredAssignment541)
    (rows : Nat → Option ResolvedEffectTree)
    (prov : OlderBindingProvenance decls old seed.assignment) (rOK : OlderResolvedRowFrame rows old)
    (d nd e ne : Nat) (older : d ≤ e) (current : nd ≤ ne)
    (had : ∃ p, prepareOlderOriginNoPayloadTable s seed decls old rows prov rOK d nd = some p) :
    ∃ p, prepareOlderOriginNoPayloadTable s seed decls old rows prov rOK e ne = some p := by
  unfold prepareOlderOriginNoPayloadTable at had ⊢
  rw [balanced_preparation_is_exactly_lossless_regrouping_then_full_local_coverage] at had ⊢
  obtain ⟨views,ks,cs,kept,got,read,all⟩ := had
  exact ⟨views,ks,cs,kept,got,read,fun k hk =>
    raising_the_two_payload_budgets_preserves_a_previously_certified_written_pair
      seed decls old rows prov rOK d nd e ne older current k (all k hk)⟩

end Yulang.G21OriginalKind535.FixedEffect545
