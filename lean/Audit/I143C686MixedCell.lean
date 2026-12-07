import Yulang.I143MixedCellVariance686
import Audit.I143C686Preservation

namespace Yulang.I143.C686.MixedCellAudit
open C682 C683 LayoutAudit C684
open C680.FreeAxisFamily (ar)
open CommonEffectRequestGeneration (localEnv)

def actualCell : Actual.Response := .inter a (ar a b)

theorem reads_cell (ls : Fin 2 → Common.Ty) :
    actualCell.eval Common.model (localEnv Empty.elim ls) =
      MixedCellVariance.cell (ls 0) (ls 1) := rfl

theorem not_certified : (UniversalPiece.endpoint actualCell).isNone = true := by cbv

#guard (DeepSplit.run (actual SplitParserAudit.unsigned)).residual.isSome
#guard (DeepSplit.run (actual SplitParserAudit.unsigned)).alternatives.isEmpty

end Yulang.I143.C686.MixedCellAudit

#print axioms Yulang.I143.C686.MixedCellVariance.covariant_fail
#print axioms Yulang.I143.C686.MixedCellVariance.contravariant_fail
#print axioms Yulang.I143.C686.MixedCellVariance.no_sign
#print axioms Yulang.I143.C686.MixedCellAudit.reads_cell
#print axioms Yulang.I143.C686.MixedCellAudit.not_certified
