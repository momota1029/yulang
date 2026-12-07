import Yulang.I143MaskedUniversalPiece688
import Audit.I143C688MaskedRecord

namespace Yulang.I143.C688.UniversalMaskAudit
open Yulang.I143.C687
open C683.LayoutAudit (a b)
open C680.FreeAxisFamily (ar)
open MaskedRecordAudit (fragment)

#guard (MaskedUniversalPiece.decode fragment).isSome
#guard !(MaskedUniversalPiece.decode (α := Empty) (MaskedUniversalPiece.body 55 (0 : Fin 2) 0)).isSome
#guard !(MaskedUniversalPiece.decode (α := Empty)
  (Core.PresenceGeneration.TyTerm.pair
    (.union (.variant 55 (ar a a)) (.variant 56 b)) b)).isSome

theorem preserves_fragment
    (found : (MaskedUniversalPiece.decode fragment).isSome = true) :
    ((MaskedUniversalPiece.decode fragment).get found).val.term = fragment :=
  ((MaskedUniversalPiece.decode fragment).get found).property

end Yulang.I143.C688.UniversalMaskAudit

#print axioms Yulang.I143.C688.MaskedUniversalPiece.hi_bracket
#print axioms Yulang.I143.C688.MaskedUniversalPiece.at_hi
#print axioms Yulang.I143.C688.MaskedUniversalPiece.baseBound
#print axioms Yulang.I143.C688.MaskedUniversalPiece.piece
#print axioms Yulang.I143.C688.MaskedUniversalPiece.decode
#print axioms Yulang.I143.C688.UniversalMaskAudit.preserves_fragment
