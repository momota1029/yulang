import Yulang.I144CandidateSafetyC691

/-! The new, generic let model assumes a modeled least computation for
the right-hand side. This genuinely polymorphic generalized RHS does not
meet that compile criterion. It remains original source, not rejection. -/
namespace Yulang.I144.C691.RemainingBoundary
open C690.Fragment (Program F)
open C690.Interface (Typed Admissible)
open CommonEffectRecursiveSource (Typing Binding)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C689
open Yulang.I143.C679.LetEta (pure comp_refl)
open C690.ValuationObstruction (positive positive_typed)
open C691.BinderControls (tbl boolean sendAST)

def identity : Resolved 1 := .lam (.var 0)
def uses : Resolved 1 :=
  .pair (.app (.var 0) (.lit .int))
    (.pair (.app (.var 0) (.lit .bool)) (.app sendAST (.var 1)))
def input : SymbolicEntry.Input 1 := ⟨tbl,.lam (.letE identity uses)⟩
def program : Program 1 1 := .family input

theorem identity_at {S : List CommonEffectRecursiveSource.SemanticSignature} {Γ : List (Binding 1)}
    (a : Computation) :
    Typing S Γ identity.embed (pure (Comp.arrow Common.model a a)) :=
  (C690.BindingConstructors.identity_scheme _ _ _).mpr ⟨a,comp_refl _⟩

theorem poly_application {S : List CommonEffectRecursiveSource.SemanticSignature} (Γ : List (Binding 1))
    (b : Inference.Base) :
    Typing S (.poly identity.embed Γ :: Γ) ((.app (.var 0) (.lit b) : Resolved 1).embed)
      (pure (.base b)) := by
  let value : Computation := pure (.base b)
  have fn : Typing S (.poly identity.embed Γ :: Γ) (.var 0)
      (Comp.arrow Common.model value value,Common.rowEmpty) :=
    .var rfl (.poly (identity_at value) (Common.rowEmpty_le _))
  exact .app fn (.lit (comp_refl _))
    ⟨Common.subtype_refl _,fun _ h => h.elim False.elim False.elim⟩

theorem source_positive : ∃ out, Typed program positive out := by
  let S := SymbolicTyping.semantics tbl positive
  let Γ : List (Binding 1) := [.mono boolean]
  let Δ := .poly identity.embed Γ :: Γ
  obtain ⟨A,B,ef,callee,argument,above⟩ :=
    (Typing.app_iff S [] sendAST.embed (.lit .bool) _).mp positive_typed
  have lu : Typing S Δ (.var 1) A :=
    .var rfl (.mono ((Typing.lit_iff _ _ _ _).mp argument))
  have sendTyped : Typing S Δ (.app sendAST.embed (.var 1)) C690.ValuationObstruction.result :=
    .app (C690.CaptureTransport.closed_weakening callee Δ) lu above
  have rest := Typing.pair (poly_application (S := S) Γ .bool) sendTyped (comp_refl _)
  have joined := Typing.pair (poly_application (S := S) Γ .int) rest (comp_refl _)
  have body := Typing.letValue rfl (identity_at (S := S) (Γ := Γ) boolean) joined
  exact ⟨_,Typing.lam (a := boolean) body (comp_refl _)⟩

theorem pending : BoundLambda.candidate program =
    .before (.before (.inherited (.deferred ⟨.family input⟩))) := rfl

theorem actual_candidate_gap :
    F program ∧ Admissible program ∧ (∃ out, Typed program positive out) ∧
      (BoundLambda.candidate program).results = [] :=
  ⟨by decide,by simp [Admissible,program,input,tbl,C690.Controls.send],source_positive,by rw [pending]; rfl⟩

end Yulang.I144.C691.RemainingBoundary
