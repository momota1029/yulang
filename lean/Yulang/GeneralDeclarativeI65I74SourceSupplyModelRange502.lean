import Yulang.GeneralDeclarativeI65I74SourceSupplyAdapters502

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open RetainedFull445 (FullProblem)
open GeneralDeclarations (Declaration)
open CandidateTape485 (OriginalRosterCell485)

def OldModelClashRefutation502 {p : FullProblem} (s : SourceLedger502 p) : Prop :=
  ∀ key, KnownClash502 s key → ∀ d, OriginalRosterCell485 p key.index (key.ordinal,d) →
    ∀ m : I72.Model, Fits p.old.state m → ¬ ModelHead502 p m d

/-- An actual old-model refutation of the semantic head is strong enough
for both consumers. A proof for retained models alone is not used here. -/
theorem one_original_old_model_refutation_can_supply_both_model_ranges502
    {p : FullProblem} {s : SourceLedger502 p} (strong : OldModelClashRefutation502 s) :
    SourceModelSound502 s := by
  constructor
  · intro m fit i ord d located positive
    obtain ⟨key,iAt,oAt,known⟩ := positive
    exact strong key known d (iAt.symm ▸ oAt.symm ▸ located) m fit.1
  · intro key known d located m fit capture read
    exact strong key known d located m fit
      ⟨capture,GeneralDeclarativeI65.deep_heads_sound read m fit⟩

/-- Exactly the extra property needed to move *all* predicates back
from retained fitting models to arbitrary old fitting models. It is
identity-of-model conservativity, not existence of some repaired model. -/
theorem lifting_all_retained_only_evidence_back_to_old_fits_requires_identity_conservativity502
    (s : FullState) :
    (∀ P : I72.Model → Prop, (∀ m, FitsFull s m → P m) → ∀ m, Fits s.base m → P m) ↔
      (∀ m, Fits s.base m → FitsFull s m) := by
  constructor
  · intro transport
    exact transport (FitsFull s) (fun _ fit => fit)
  · intro lifts P typed m fit
    exact typed m (lifts m fit)

theorem a_separating_old_model_blocks_generic_evidence_back_transport502
    (s : FullState) (m : I72.Model) (old : Fits s.base m) (notRetained : ¬ FitsFull s m) :
    ¬ (∀ P : I72.Model → Prop, (∀ x, FitsFull s x → P x) → ∀ x, Fits s.base x → P x) :=
  fun generic => notRetained
    ((lifting_all_retained_only_evidence_back_to_old_fits_requires_identity_conservativity502 s).mp
      generic m old)

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
