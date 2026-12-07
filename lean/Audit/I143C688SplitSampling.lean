import Yulang.I143SplitSampling688
import Audit.I143C688CheckedFinal

namespace Yulang.I143.C688.SplitSamplingAudit
open Yulang.I143.C687
open SplitSampling
open C683.LayoutAudit (a b)
open C680.FreeAxisFamily (ar)

def localFamily : Core.PresenceGeneration.TyTerm (Empty ⊕ Fin 2) := .union (ar a a) b
def actualDomain : Core.PresenceGeneration.TyTerm (Empty ⊕ Fin 2) :=
  .union (.variant 55 (ar a a)) (.variant 55 b)

theorem factor_real_domain :
    SameHeadFactor.normalize actualDomain = .variant 55 localFamily := by cbv

theorem local_bound_is_exact (c : Common.Ty) :
    (∀ A B, Common.Subtype c (whole A B)) ↔ Common.Subtype c lower := lower_exact c

#guard (CheckedFinal.run (C683.LayoutAudit.actual FactoredAudit.sameTagUnion)).residual.isSome

end Yulang.I143.C688.SplitSamplingAudit

#print axioms Yulang.I143.C688.SplitSampling.lower_from_override
#print axioms Yulang.I143.C688.SplitSampling.lower_exact
#print axioms Yulang.I143.C688.SplitSampling.sample_compare
#print axioms Yulang.I143.C688.SplitSampling.below_lower_fails
#print axioms Yulang.I143.C688.SplitSampling.diagonal_lower_rejected
#print axioms Yulang.I143.C688.SplitSamplingAudit.factor_real_domain
