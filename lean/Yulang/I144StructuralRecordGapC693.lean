import Yulang.I144StructuralControlsC693
namespace Yulang.I144.C693.Structural.RecordGap

open Yulang.I144.C692
open C691
open C690.Fragment (Program)
open C690.Interface (Typed)
open CommonEffectRecursiveSource (Typing Binding)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C689
open Yulang.I143.C679.LetEta (pure comp_refl)

open CommonEffectRecursiveSource (SemanticSignature)
open EscapeControls (withF)
open PolyControls (tbl identity applyLocal sendAST)
open C690.Fragment (F)
open C690.Interface (Admissible)

-- The open record is inside the stored lambda, not outside it.
def nestedRhs : Resolved 1 := .lam (.record 17 (.app (.var 1) (.var 0)) .emptyRecord)

def raw : SymbolicEntry.Input 1 := ⟨tbl,.lam (.letE identity (.letE nestedRhs
  (.pair (.pair (applyLocal .int) (applyLocal .bool)) (.app sendAST (.var 2)))))⟩
def program : Program 1 1 := .family raw

def saved (Γ : List (Binding 1)) : List (Binding 1) := .poly nestedRhs.embed (withF Γ) :: withF Γ
def result (a : Computation) : Computation := (Common.model.record 17 a.1 Common.model.exactEmpty,a.2)

theorem rhs_typed (S : List SemanticSignature) (Γ : List (Binding 1)) (a : Computation) :
    Typing S (withF Γ) nestedRhs.embed (pure (Comp.arrow Common.model a (result a))) := by
  have x : Typing S (.mono a :: Γ) (.var 0) a := .var rfl (.mono (comp_refl _))
  have call := (PolyEta.forward_body S Γ (withF Γ) (.var 0) 0 rfl a a).mpr x
  have nilT : Typing S (.mono a :: withF Γ) .emptyRecord (pure Common.model.exactEmpty) := .emptyRecord (comp_refl _)
  have recordT : Typing S (.mono a :: withF Γ) (.record 17 (.app (.var 1) (.var 0)) .emptyRecord) (result a) :=
    .record call nilT Common.exactEmpty_below_width
      ⟨Common.subtype_refl _,fun _ h => h.elim id False.elim⟩
  exact .lam (a := a) recordT (comp_refl _)

theorem call_typed (S : List SemanticSignature) (Γ : List (Binding 1)) (b : Inference.Base) :
    Typing S (saved Γ) (applyLocal b).embed (result (pure (.base b))) := by
  let a : Computation := pure (.base b)
  have fn : Typing S (saved Γ) (.var 0) (pure (Comp.arrow Common.model a (result a))) :=
    .var rfl (.poly (rhs_typed S Γ a) (Common.rowEmpty_le _))
  exact .app fn (.lit (comp_refl a)) ⟨Common.subtype_refl _,fun _ h => h.elim False.elim id⟩

theorem typed_at_all_centers (v : Fin 1 → Common.Ty) : ∃ out, Typed program v out := by
  let S := SymbolicTyping.semantics tbl v
  let a := NestedInhabitation.closedArg v
  let Γ : List (Binding 1) := [.mono a]
  have fn := C690.CaptureTransport.closed_weakening (NestedInhabitation.send_at_center v) (saved Γ)
  have argument : Typing S (saved Γ) (.var 2) a := .var rfl (.mono (comp_refl _))
  have side : Typing S (saved Γ) (.app sendAST.embed (.var 2)) (NestedInhabitation.handled v) :=
    .app fn argument ⟨Common.subtype_refl _,fun _ h => h.elim False.elim id⟩
  have inner := Typing.pair (Typing.pair (call_typed S Γ .int) (call_typed S Γ .bool) (comp_refl _)) side (comp_refl _)
  have second := Typing.letValue rfl (rhs_typed S Γ a) inner
  exact ⟨_,.lam (a := a) (.letValue rfl (C691.RemainingBoundary.identity_at a) second) (comp_refl _)⟩

def packet : FamilyResidual.Packet raw := FamilyResidual.packet raw

theorem actual_unmodified_residual : candidate program = .prior (.old (.inherited (.residual raw packet))) := rfl

theorem gap_inside : F program ∧ Admissible program := ⟨by decide,C690.ValuationObstruction.program_admissible⟩

theorem actual_empty_answers : (candidate program).answers = [] := by rw [actual_unmodified_residual]; rfl

theorem pending_not_rejection : (candidate program).rejects = false := by rw [actual_unmodified_residual]; rfl

theorem refute_exact : ¬ FixedExact := by
  intro h
  let v : C690.Interface.Valuation program := fun _ => .base .bool
  obtain ⟨out,typed⟩ := typed_at_all_centers v
  obtain ⟨p,inAnswers,_⟩ := (h program gap_inside.2 gap_inside.1 v out).mp typed
  rw [actual_empty_answers] at inAnswers
  exact List.not_mem_nil inAnswers

theorem refute_principal : ¬ FixedPrincipal := by
  intro h
  let v : C690.Interface.Valuation program := fun _ => .base .bool
  obtain ⟨out,typed⟩ := typed_at_all_centers v
  obtain ⟨p,inAnswers,_⟩ := h program gap_inside.2 gap_inside.1 ⟨v,out,typed⟩
  rw [actual_empty_answers] at inAnswers
  exact List.not_mem_nil inAnswers

end Yulang.I144.C693.Structural.RecordGap
