import Yulang.I143BaseOrder689
import Audit.I143C689Relocation

namespace Yulang.I143.C689.LiteralAudit
open Yulang.I143.C687
open Yulang.I143.C689.SymbolicAudit (positive)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Common (Ty)
open Yulang.I141.C675 (Resolved)

def literalSource : Resolved 1 :=
  .lam (.handler .all 0 (.request 2 (.lit .unit)) (.var 0)
    (.app (.var 1) (.lit .bool)))

theorem same_body_shape_except_arm :
    literalSource.embed = LiteralResume.lambda 2 0 .bool := rfl

theorem top_allows_literal :
    Typing (SymbolicTyping.semantics positive.table (fun _ => .top)) [] literalSource.embed
      (LiteralResume.minimum 71 .top) :=
  (LiteralResume.lambda_exact _ 2 0 71 71 .top .top rfl rfl .bool _).mpr
    ⟨CommonEffectTypeNormalisation.subtype_top _,C679.LetEta.comp_refl _⟩

theorem int_blocks_literal (out : Computation) :
    ¬ Typing (SymbolicTyping.semantics positive.table (fun _ => .base .int)) [] literalSource.embed out := by
  intro h
  have lower := ((LiteralResume.lambda_exact _ 2 0 71 71 (.base .int) (.base .int) rfl rfl .bool _).mp h).1
  have no := (BaseOrder.base_iff _ _).mp lower
  contradiction

end Yulang.I143.C689.LiteralAudit
#print axioms Yulang.I143.C689.LiteralResume.argument_lower
#print axioms Yulang.I143.C689.LiteralResume.body_exact
#print axioms Yulang.I143.C689.LiteralResume.lambda_exact
#print axioms Yulang.I143.C689.BaseOrder.base_iff
#print axioms Yulang.I143.C689.LiteralAudit.top_allows_literal
#print axioms Yulang.I143.C689.LiteralAudit.int_blocks_literal
