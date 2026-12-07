import Yulang.I143LatticeExpose680
import Yulang.I143ShapedDiagonal680

namespace Yulang.I143.C680.LatticeAudit
open Yulang.I143.C679
open CommonEffectFormula (Formula)
open Core.PresenceGeneration (TyTerm)
open AnnotatedFamily (ar)

private def named : StructuredUpper.Capture Empty :=
  ⟨.empty,.empty,.empty,.empty,.empty,.empty,.base .unit,.base .unit,
    ar .bottom .top,.bottom⟩
private def half : AxesUpper.Axes 2 Empty := ⟨0,0,1,named⟩
private def body : Formula 1 (Empty ⊕ Fin 2) :=
  .core (.and (.tyLe half.sides.1 (.inter half.sides.2 half.sides.2)) .top)

theorem whole_core_hidden : (AxesUpper.factor some body).tests.isEmpty = true := by cbv

theorem both_exposed : (AxesUpper.factor some (LatticeExpose.pass body)).tests.length = 2 := by cbv

private def liveOr : Formula 1 (Empty ⊕ Fin 2) :=
  .core (.or (.tyLe half.sides.1 (.inter half.sides.2 half.sides.2)) .bot)

theorem live_or_not_extracted :
    (AxesUpper.factor some (LatticeExpose.pass liveOr)).tests.isEmpty = true := by cbv

private def capturedOutside : TyTerm (Empty ⊕ Fin 2) := half.sides.2
private def localEscapes : TyTerm (Empty ⊕ Fin 2) := .var (.inr 0)
private def partlyCaptured : Formula 1 (Empty ⊕ Fin 2) :=
  .core (.tyLe half.sides.1 (.inter capturedOutside localEscapes))

theorem mixed_capture_leaves_local :
    (AxesUpper.factor some (LatticeExpose.pass partlyCaptured)).tests.length = 1 := by cbv

end Yulang.I143.C680.LatticeAudit

#print axioms Yulang.I143.C680.LatticeExpose.comparison_exact
#print axioms Yulang.I143.C680.LatticeExpose.exposed_exact
#print axioms Yulang.I143.C680.LatticeAudit.whole_core_hidden
#print axioms Yulang.I143.C680.LatticeAudit.both_exposed
#print axioms Yulang.I143.C680.LatticeAudit.live_or_not_extracted
#print axioms Yulang.I143.C680.LatticeAudit.mixed_capture_leaves_local
#print axioms Yulang.I143.C680.ShapedDiagonal.pointwise
#print axioms Yulang.I143.C680.ShapedDiagonal.universal
#print axioms Yulang.I143.C680.ShapedDiagonal.Upper.universal
#print axioms Yulang.I143.C680.ShapedDiagonal.Upper.two_sentinels
