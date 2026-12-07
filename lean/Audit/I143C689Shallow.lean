import Yulang.I143ShallowBoundary689
import Audit.I143C689Outer

namespace Yulang.I143.C689.ShallowAudit
open Yulang.I143.C687
open Yulang.I143.C689.SymbolicAudit (positive wrongDecl expected)
open Yulang.I143.C689.OuterAudit (actual_prevaluation)
open CommonEffectRecursiveSource (Typing)

def twoValues : Fin 2 → Common.Ty := fun i => if i = 0 then .base .int else .base .bool

theorem distinct_declarations_still_have_raw_typing :
    Typing (SymbolicTyping.semantics wrongDecl.table twoValues) [] wrongDecl.ast.embed
      (ShallowBoundary.mixedMinimum 71 (.base .int) (.base .int)) :=
  (ShallowBoundary.lambda_exact _ 2 0 71 72 (.base .int) (.base .int) rfl rfl _).mpr
    (C679.LetEta.comp_refl _)

theorem distinct_declarations_not_uniform :
    ¬ SymbolicTyping.Uniform wrongDecl := by
  intro all
  obtain ⟨a,h⟩ := (SymbolicTyping.returns_iff_uniform wrongDecl).mpr all
  have deferred : SymbolicEntry.infer wrongDecl = .deferred wrongDecl := rfl
  rw [deferred] at h
  contradiction

theorem actual_return_not_pure (v : Fin 2 → Common.Ty) :
    ¬ SymbolicTyping.TypingAt positive v (ShallowBoundary.pureMinimum (v 0) (v 0)) :=
  ShallowBoundary.cannot_return_pure _ _ actual_prevaluation v

end Yulang.I143.C689.ShallowAudit
#print axioms Yulang.I143.C689.ShallowBoundary.body_exact
#print axioms Yulang.I143.C689.ShallowBoundary.lambda_exact
#print axioms Yulang.I143.C689.ShallowBoundary.cannot_hide_row
#print axioms Yulang.I143.C689.ShallowBoundary.cannot_return_pure
#print axioms Yulang.I143.C689.ShallowAudit.distinct_declarations_still_have_raw_typing
#print axioms Yulang.I143.C689.ShallowAudit.distinct_declarations_not_uniform
#print axioms Yulang.I143.C689.ShallowAudit.actual_return_not_pure
