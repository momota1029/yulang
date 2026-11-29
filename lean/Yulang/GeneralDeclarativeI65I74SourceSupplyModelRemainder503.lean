import Yulang.GeneralDeclarativeI65I74SourceSupplyClashCatalogue503
import Yulang.GeneralDeclarativeI65I74SourceSupplySignedReplay502
import Yulang.GeneralDeclarativeI65I74SourceSupplyModelRange502

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open RetainedFull445 (FullProblem)
open G06Scope498

/-- Propositional receipt existence, not an executable choice of the
right producer. The G04 replay requires an already granted event;
the G05/G06 selections use classical independent source truth. -/
theorem logical_finite_source_certificates_for_any_independent_ledger503
    (p : FullProblem) (s : SourceLedger502 p) :
    SourceCertificates502 s := by
  refine ⟨?_,⟨sourceCandidateCatalogue503 s,the_finite_G05_local_certificate_exists_for_every_independent_ledger503 s⟩,?_⟩
  · obtain ⟨emit,qualified⟩ := the_existing_scoped_G04_replay_fills_the_signed_supply_both_ways502
    exact ⟨emit,fun n gd pos rel basis event => qualified n p gd pos rel basis event⟩
  · refine ⟨sourceClashCatalogue503 s,?_,?_⟩
    · intro key token accepted
      exact ((every_independent_ledger_has_an_exact_finite_positive_clash_catalogue503 s key token).mp accepted).1
    · intro key meaning
      exact ⟨[],(every_independent_ledger_has_an_exact_finite_positive_clash_catalogue503 s key []).mpr
        ⟨meaning,rfl⟩⟩

/-- Formal residual of the fixed I-102 target at the level of
propositional existence. It does not grant any model fact. -/
def SourceSupplyModelRemainder503 : Prop :=
  ∀ (p : FullProblem) (request : I72.Request),
    OriginalRequest502 p.old.state p.old.root request →
    ∀ s : SourceLedger502 (focusSource502 p request), SourceModelSound502 s

theorem fixed_source_supply_is_equivalent_to_its_separate_model_obligation503 :
    SourceSupply ↔ SourceSupplyModelRemainder503 := by
  constructor
  · intro full p q actual s
    exact (full p q actual s).2.2
  · intro models p q actual s
    refine ⟨?_,logical_finite_source_certificates_for_any_independent_ledger503 _ s,models p q actual s⟩
    intro n gd pos rel coords scope
    exact an_actual_visit_stage_supplies_exact_G05_inputs502 scope

/-- A stronger same-old-state refutation works for both lanes at any
actually anchored site, without an implication from FitsFull to Fits. -/
theorem old_model_head_refutation_at_each_actual_source_stage_would_fill_the_model_remainder503
    (old : ∀ (p : FullProblem) (request : I72.Request),
      OriginalRequest502 p.old.state p.old.root request →
      ∀ s : SourceLedger502 (focusSource502 p request), OldModelClashRefutation502 s) :
    SourceSupplyModelRemainder503 :=
  fun p q actual s => one_original_old_model_refutation_can_supply_both_model_ranges502 (old p q actual s)

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
