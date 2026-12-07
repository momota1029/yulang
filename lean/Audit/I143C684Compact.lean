import Yulang.I143CompactProfile684
import Audit.I143C684Split

namespace Yulang.I143.C684.CompactAudit
open C683 LatticeAudit
def original := DualPiece.fromSplit (SplitAudit.recognized.get SplitAudit.recognized_true).val
def compacted := CompactProfile.compactSource original
theorem distinct : compacted.normal.keys false = [8,1,2] ∧ compacted.normal.keys true = [8,2] := ⟨rfl,rfl⟩
theorem syntax_preserved : compacted.code = closedMismatch := by
  exact (SplitAudit.recognized.get SplitAudit.recognized_true).property
end Yulang.I143.C684.CompactAudit

#print axioms Yulang.I143.C684.CompactProfile.reindex
#print axioms Yulang.I143.C684.CompactProfile.compact_exact
#print axioms Yulang.I143.C684.CompactAudit.distinct
#print axioms Yulang.I143.C684.CompactAudit.syntax_preserved
