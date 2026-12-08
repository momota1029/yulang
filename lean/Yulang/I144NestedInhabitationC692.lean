import Yulang.I144NestedClosedC692

/-! The ground principal certificate at Bool is not a test for global
existence. The actual nested source is independently inhabited at every
semantic centre, even when a previously chosen argument would fail. -/
namespace Yulang.I144.C692.NestedInhabitation
open C691
open C690.Interface (Typed)
open CommonEffectRecursiveSource (Binding Typing)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I143.C687 Yulang.I143.C689
open Yulang.I143.C679.LetEta (pure comp_refl)
open EscapeControls (withF withG twoLets)

def closedArg (v : Fin 1 → Common.Ty) : Computation := FixedSend.domain (v 0)
def handled (v : Fin 1 → Common.Ty) : Computation := FixedSend.requested 71 (v 0)
def result (v : Fin 1 → Common.Ty) : Computation :=
  pure (Comp.arrow Common.model (closedArg v)
    (C690.FamilySemantics.productComp
      (C690.FamilySemantics.productComp (pure (.base .int)) (pure (.base .bool))) (handled v)))

theorem send_at_center (v : Fin 1 → Common.Ty) :
    Typing (scopes := 1) (SymbolicTyping.semantics PolyControls.tbl v) [] PolyControls.sendAST.embed
      (FixedSend.minimum 71 (v 0)) :=
  (FixedSend.semantic_minimum _ _ _).mpr (comp_refl _)

theorem real_source_at_every_center (v : Fin 1 → Common.Ty) : Typed twoLets v (result v) := by
  let S := SymbolicTyping.semantics PolyControls.tbl v
  let a := closedArg v
  let Γ : List (Binding 1) := [.mono a]
  have fn : Typing S (withG Γ) PolyControls.sendAST.embed (FixedSend.minimum 71 (v 0)) :=
    C690.CaptureTransport.closed_weakening (send_at_center v) (withG Γ)
  have arg : Typing S (withG Γ) (.var 2) a := .var rfl (.mono (comp_refl _))
  have call : Typing S (withG Γ) (.app PolyControls.sendAST.embed (.var 2)) (handled v) :=
    .app fn arg ⟨Common.subtype_refl _,fun _ h => h.elim False.elim id⟩
  have uses := Typing.pair
    (Typing.pair (EscapeControls.g_call (S := S) Γ .int) (EscapeControls.g_call (S := S) Γ .bool) (comp_refl _))
    call (comp_refl _)
  have nested := Typing.letValue rfl (EscapeControls.delayed_typed (S := S) Γ a) uses
  exact .lam (a := a)
     (.letValue rfl (C691.RemainingBoundary.identity_at a) nested) (comp_refl _)

theorem optimized_residual_at_every_center (v : Fin 1 → Common.Ty) :
    (Prune.packet EscapeControls.twoLetsInput).formula.Holds (FamilyResidual.assignment v (result v)) :=
  ((Prune.packet EscapeControls.twoLetsInput).exact _ _).mpr (real_source_at_every_center v)

end Yulang.I144.C692.NestedInhabitation
