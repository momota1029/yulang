import Yulang.I143MaskedRecordPayload688
import Audit.I143C688LegacyBarrier
import Audit.I143C688CheckedFinal

namespace Yulang.I143.C688.MaskedRecordAudit
open Common (Ty Subtype)
open Yulang.I143.C687
open C683.LayoutAudit (actual a b)
open C680.FreeAxisFamily (ar)
open CommonEffectRequestGeneration (localEnv)
open Core.PresenceGeneration (TyTerm)
open MaskedRecordPayload

def fragment : TyTerm (Empty ⊕ Fin 2) :=
  .pair (.union (.variant 55 (ar a a)) (.variant 55 b)) b

theorem inside_real_record :
    FactoredAudit.sameTagUnion = NegativeAudit.shape (ar fragment .top) := rfl

theorem observed_fragment (e : Fin 2 → Ty) :
    fragment.eval Common.model (localEnv Empty.elim e) = rawField 55 (e 0) (e 1) := rfl

theorem actual_fragment_exact_lower (R : Ty) :
    (∀ e : Fin 2 → Ty, Subtype R (fragment.eval Common.model (localEnv Empty.elim e))) ↔
      Subtype R (Common.pair (Common.variant 55 SplitSampling.lower) .bottom) := by
  simp only [observed_fragment]
  rw [← exact_field 55 R]
  exact ⟨fun all A B => all (fun i => if i = 0 then A else B),
    fun all e => all (e 0) (e 1)⟩

#guard (CheckedFinal.run (actual FactoredAudit.sameTagUnion)).residual.isSome

end Yulang.I143.C688.MaskedRecordAudit

#print axioms Yulang.I143.C688.MaskedRecordPayload.variant
#print axioms Yulang.I143.C688.MaskedRecordPayload.withObservedSlot
#print axioms Yulang.I143.C688.MaskedRecordPayload.equivalent_view
#print axioms Yulang.I143.C688.MaskedRecordPayload.exact_field
#print axioms Yulang.I143.C688.MaskedRecordAudit.inside_real_record
#print axioms Yulang.I143.C688.MaskedRecordAudit.observed_fragment
#print axioms Yulang.I143.C688.MaskedRecordAudit.actual_fragment_exact_lower
