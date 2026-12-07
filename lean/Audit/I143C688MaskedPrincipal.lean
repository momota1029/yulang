import Yulang.I143MaskedSingleton688
import Audit.I143C688MaskedOutcome

namespace Yulang.I143.C688.MaskedPrincipalAudit
open Yulang.I143.C687
open C683.LayoutAudit (actual)
open Yulang.I142.C677 (Input)

#guard [AdaptiveMeetAudit.unsupported, FactoredAudit.sameTagUnion].all (fun t =>
  let i := actual t
  CheckedMasked.covered i && (CheckedMasked.run i).alternatives.length == 1 &&
    !(CheckedMasked.run i).residual.isSome)

theorem principal_on_real (ad : (actual FactoredAudit.sameTagUnion).Admissible)
    (ok : CheckedMasked.covered (actual FactoredAudit.sameTagUnion) = true)
    (one : (CheckedMasked.run (actual FactoredAudit.sameTagUnion)).alternatives.length = 1) :
    ScopedPrincipality.Principal (actual FactoredAudit.sameTagUnion)
      (CheckedMasked.run (actual FactoredAudit.sameTagUnion)) :=
  MaskedSingleton.singleton_principal _ ad ok one

end Yulang.I143.C688.MaskedPrincipalAudit

#print axioms Yulang.I143.C688.MaskedSingleton.self_covers
#print axioms Yulang.I143.C688.MaskedSingleton.singleton_principal
#print axioms Yulang.I143.C688.MaskedPrincipalAudit.principal_on_real
