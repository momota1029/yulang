import Yulang.I144PolyReturnEntryC692

namespace Yulang.I144.C692.EscapeControls
open C691
open C690.Fragment (Program F)
open C690.Interface (Admissible Typed)
open CommonEffectRecursiveSource (Typing Binding Expr)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C689
open Yulang.I143.C679.LetEta (pure comp_refl)
open C690.ValuationObstruction (positive positive_typed)
open PolyControls (escaping escapingInput tbl identity sendAST boolean)

def exposedPlan : Escape.Plan escapingInput.table escapingInput.ast :=
  (Escape.compile escapingInput.table escapingInput.ast).get (by rfl)

theorem escaping_actual : Escape.candidate escaping = .symbolic escapingInput exposedPlan := rfl

theorem escaping_principal :
    ∃ a ∈ (Escape.candidate escaping).results, ∀ v out, Typed escaping v out ↔ a.Up v out :=
  Escape.actual_principal escapingInput exposedPlan escaping_actual

theorem escaping_inhabited :
    ∃ out, ∃ a ∈ (Escape.candidate escaping).results, a.Up positive out := by
  obtain ⟨out,typed⟩ := PolyControls.escaping_typed
  exact ⟨out,(Escape.actual_exact escapingInput exposedPlan escaping_actual positive out).mp typed⟩

def exposedTwiceBody : Resolved 1 :=
  .letE (.lam PolyControls.capturedRhs) (.pair (.pair (.var 0) (.var 0)) (.app sendAST (.lit .bool)))
def twiceInput : SymbolicEntry.Input 1 := ⟨tbl,.lam exposedTwiceBody⟩
def twiceProgram : Program 1 1 := .family twiceInput
def twiceBody : PolyReturn.Packet tbl 1 exposedTwiceBody :=
  (PolyReturn.compile tbl 1 exposedTwiceBody).get (by rfl)

theorem twice_actual :
    Escape.candidate twiceProgram = .symbolic twiceInput (.lambda exposedTwiceBody twiceBody) := rfl

def twoPicks (first second : Computation) : twiceBody.code.Params := ((first,second),())

theorem two_picks_admitted (shared first second : Computation) :
    twiceBody.code.Holds positive (BoundLambda.env shared) (twoPicks first second) :=
  ⟨⟨trivial,trivial⟩,⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩⟩,trivial,comp_refl _⟩

theorem two_picks_keep_capture (v : Fin 1 → Common.Ty) (shared first second : Computation) :
    ∃ side, twiceBody.code.read v (BoundLambda.env shared) (twoPicks first second) =
      C690.FamilySemantics.productComp
        (C690.FamilySemantics.productComp
          (GeneralizedCapture.closure first (C690.FamilySemantics.productComp first shared))
          (GeneralizedCapture.closure second (C690.FamilySemantics.productComp second shared))) side := ⟨_,rfl⟩

def delayedBody : Resolved 1 := .app (.var 1) (.var 0)
def delayed : Resolved 1 := .lam delayedBody
def twoLetsBody : Resolved 1 := .letE identity (.letE delayed
  (.pair
    (.pair (PolyControls.applyLocal .int) (PolyControls.applyLocal .bool))
    (.app sendAST (.var 2))))
def twoLetsInput : SymbolicEntry.Input 1 := ⟨tbl,.lam twoLetsBody⟩
def twoLets : Program 1 1 := .family twoLetsInput

def withF (Γ : List (Binding 1)) : List (Binding 1) := .poly identity.embed Γ :: Γ
def withG (Γ : List (Binding 1)) : List (Binding 1) := .poly delayed.embed (withF Γ) :: withF Γ

theorem delayed_typed {S : List CommonEffectRecursiveSource.SemanticSignature} (Γ : List (Binding 1))
    (a : Computation) :
    Typing S (withF Γ) delayed.embed (pure (Comp.arrow Common.model a a)) := by
  apply Typing.lam (a := a) (b := a) _ (comp_refl _)
  change Typing S (.mono a :: withF Γ) (.app (.var 1) (.var 0)) a
  have fn : Typing S (.mono a :: withF Γ) (.var 1)
      (Comp.arrow Common.model a a,Common.rowEmpty) :=
    .var rfl (.poly (C691.RemainingBoundary.identity_at a) (Common.rowEmpty_le _))
  have supplied : Typing S (.mono a :: withF Γ) (.var 0) a := .var rfl (.mono (comp_refl _))
  exact .app fn supplied ⟨Common.subtype_refl _,fun _ h => h.elim False.elim id⟩

theorem g_call {S : List CommonEffectRecursiveSource.SemanticSignature} (Γ : List (Binding 1))
    (b : Inference.Base) :
    Typing S (withG Γ) (PolyControls.applyLocal b).embed (pure (.base b)) := by
  let val : Computation := pure (.base b)
  change Typing S (withG Γ) (.app (.var 0) (.lit b)) val
  have fn : Typing S (withG Γ) (.var 0) (Comp.arrow Common.model val val,Common.rowEmpty) :=
    .var rfl (.poly (delayed_typed Γ val) (Common.rowEmpty_le _))
  exact .app fn (.lit (comp_refl _)) ⟨Common.subtype_refl _,fun _ h => h.elim False.elim id⟩

theorem two_lets_typed : ∃ out, Typed twoLets positive out := by
  let S := SymbolicTyping.semantics tbl positive
  let Γ : List (Binding 1) := [.mono boolean]
  obtain ⟨A,_,_,fn,a,above⟩ := (Typing.app_iff S [] sendAST.embed (.lit .bool) _).mp positive_typed
  have substituted : Typing S (withG Γ) (.var 2) A :=
    .var rfl (.mono ((Typing.lit_iff _ _ _ _).mp a))
  have sendTyped : Typing S (withG Γ) (.app sendAST.embed (.var 2)) C690.ValuationObstruction.result :=
    .app (C690.CaptureTransport.closed_weakening fn (withG Γ)) substituted above
  have uses := Typing.pair
    (Typing.pair (g_call (S := S) Γ .int) (g_call (S := S) Γ .bool) (comp_refl _))
    sendTyped (comp_refl _)
  have nested := Typing.letValue rfl (delayed_typed (S := S) Γ boolean) uses
  exact ⟨_,.lam (a := boolean)
    (.letValue rfl (C691.RemainingBoundary.identity_at boolean) nested) (comp_refl _)⟩

theorem two_lets_still_pending : Escape.candidate twoLets =
    .inherited (.inherited (.before (.before (.inherited (.deferred ⟨.family twoLetsInput⟩))))) := rfl

theorem two_lets_is_real_gap :
    F twoLets ∧ Admissible twoLets ∧ (∃ out, Typed twoLets positive out) ∧
      (Escape.candidate twoLets).results = [] :=
  ⟨by decide,C690.ValuationObstruction.program_admissible,two_lets_typed,by rw [two_lets_still_pending]; rfl⟩

end Yulang.I144.C692.EscapeControls
