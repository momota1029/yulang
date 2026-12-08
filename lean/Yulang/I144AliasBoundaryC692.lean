import Yulang.I144AliasRejectionC692

/-! An independently typable non-forwarding generalized capture is still
an actual residual. This does not narrow F or refute the saved model. -/
namespace Yulang.I144.C692.AliasBoundary
open C691
open C690.Fragment (Program F)
open C690.Interface (Typed Admissible)
open C690.FamilySemantics (productComp)
open CommonEffectRecursiveSource (Typing Binding SemanticSignature)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C689
open Yulang.I143.C679.LetEta (pure comp_refl)
open EscapeControls (withF)
open PolyControls (tbl identity sendAST applyLocal)

def hetero : Resolved 1 := .lam (.pair (.app (.var 1) (.var 0)) (.var 0))

def body : Resolved 1 :=
  .letE identity (.letE hetero
    (.pair (.pair (applyLocal .int) (applyLocal .bool)) (.app sendAST (.var 2))))

def source : SymbolicEntry.Input 1 := ⟨tbl,.lam body⟩
def program : Program 1 1 := .family source

def withG (Γ : List (Binding 1)) : List (Binding 1) := .poly hetero.embed (withF Γ) :: withF Γ

theorem typed_non_forwarding_rhs (S : List SemanticSignature) (Γ : List (Binding 1)) (a : Computation) :
    Typing S (withF Γ) hetero.embed (pure (Comp.arrow Common.model a (productComp a a))) := by
  have x : Typing S (.mono a :: Γ) (.var 0) a := .var rfl (.mono (comp_refl _))
  have call := (PolyEta.forward_body S Γ (withF Γ) (.var 0) 0 rfl a a).mpr x
  have here : Typing S (.mono a :: withF Γ) (.var 0) a := .var rfl (.mono (comp_refl _))
  exact .lam (a := a) (.pair call here (comp_refl _)) (comp_refl _)

theorem typed_call (S : List SemanticSignature) (Γ : List (Binding 1)) (b : Inference.Base) :
    Typing S (withG Γ) (applyLocal b).embed (productComp (pure (.base b)) (pure (.base b))) := by
  let a : Computation := pure (.base b)
  have fn : Typing S (withG Γ) (.var 0) (pure (Comp.arrow Common.model a (productComp a a))) :=
    .var rfl (.poly (typed_non_forwarding_rhs S Γ a) (Common.rowEmpty_le _))
  exact .app fn (.lit (comp_refl a)) ⟨Common.subtype_refl _,fun _ h => h.elim False.elim id⟩

theorem declaratively_inhabited (v : Fin 1 → Common.Ty) : ∃ out, Typed program v out := by
  let S := SymbolicTyping.semantics tbl v
  let a := NestedInhabitation.closedArg v
  let Γ : List (Binding 1) := [.mono a]
  have fn := C690.CaptureTransport.closed_weakening (NestedInhabitation.send_at_center v) (withG Γ)
  have argument : Typing S (withG Γ) (.var 2) a := .var rfl (.mono (comp_refl _))
  have side : Typing S (withG Γ) (.app sendAST.embed (.var 2)) (NestedInhabitation.handled v) :=
    .app fn argument ⟨Common.subtype_refl _,fun _ h => h.elim False.elim id⟩
  have inner := Typing.pair (Typing.pair (typed_call S Γ .int) (typed_call S Γ .bool) (comp_refl _)) side (comp_refl _)
  have second := Typing.letValue rfl (typed_non_forwarding_rhs S Γ a) inner
  exact ⟨_,.lam (a := a) (.letValue rfl (C691.RemainingBoundary.identity_at a) second) (comp_refl _)⟩

theorem shape_admitted : F program ∧ Admissible program :=
  ⟨by decide,C690.ValuationObstruction.program_admissible⟩

def remainder : FamilyResidual.Packet source := FamilyResidual.packet source

theorem actual_pending : AliasEntry.candidate program = .inherited (.residual source remainder) := rfl

theorem preserved_models (v : Fin 1 → Common.Ty) (out : Computation) :
    remainder.formula.Holds (FamilyResidual.assignment v out) ↔ Typed program v out :=
  remainder.exact v out

theorem real_remaining_gap :
    F program ∧ Admissible program ∧ (∀ v, ∃ out, Typed program v out) ∧
      (AliasEntry.candidate program).results = [] ∧
      AliasRejection.rejected (AliasEntry.candidate program) = false :=
  ⟨shape_admitted.1, shape_admitted.2, declaratively_inhabited, by rw [actual_pending]; rfl,
    by rw [actual_pending]; rfl⟩

end Yulang.I144.C692.AliasBoundary
