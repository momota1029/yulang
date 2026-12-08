import Yulang.I146AnnotatedCallbackASTC698

/-! Exact one-argument local-call elimination for the remaining closure
boundary. The payload has the same minimum under every enclosing binder
assignment, but the call result and both effect rows are arbitrary.
This law is not yet wired into the ground lexical closure interpreter. -/
namespace Yulang.I146.C698.Shared.Assembly

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding Expr SemanticSignature)
open Yulang.I146.C698.Shared (exact_call_shape)
open Yulang.I145.C697.Arrow (fnValue evalRows arrow_le)
open Yulang.I144.C690.LetComposition (Minimum)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.I143.C679.PurePairLet (mono_var)

def localUse (payload result : Computation) (latent : Common.Row) : Computation :=
  fnValue (fnValue payload result latent) (evalRows latent result) Common.rowEmpty

theorem local_call_abstraction_models
    (S : List SemanticSignature) (Γ : List (Binding s)) (x : Expr s)
    (payload : Computation) (min : ∀ f, Minimum S (.mono f :: Γ) x payload)
    (out : Computation) :
    Typing S Γ (.lam (.app (.var 0) x)) out ↔
    ∃ result latent, Comp.le Common.model (localUse payload result latent) out := by
  rw [Typing.lam_iff]
  constructor
  · rintro ⟨f,body,result,ceiling⟩
    obtain ⟨r,applies,res⟩ := (exact_call_shape (fun _ => mono_var (v := f) rfl) (min f) body).mp result
    have fits : Comp.le Common.model f (fnValue payload r f.2) :=
      ⟨applies,Common.rowLe_refl _⟩
    have bound : Comp.le Common.model (localUse payload r f.2) (fnValue f body Common.rowEmpty) :=
      (arrow_le _ _ _ _ _ _).mpr ⟨fits,res,Common.rowLe_refl _⟩
    exact ⟨r,f.2,le_trans _ _ _ bound ceiling⟩
  · rintro ⟨r,er,ceiling⟩
    let f := fnValue payload r er
    exact ⟨f,evalRows er r,(exact_call_shape (fun _ => mono_var (v := f) rfl) (min f) _).mpr
      ⟨r,Common.subtype_refl _,comp_refl _⟩,ceiling⟩

theorem local_call_obligation_inhabited
    (S : List SemanticSignature) (Γ : List (Binding s)) (x : Expr s)
    (payload : Computation) (min : ∀ f, Minimum S (.mono f :: Γ) x payload)
    (r : Computation) (effect : Common.Row) :
    Typing S Γ (.lam (.app (.var 0) x)) (localUse payload r effect) :=
  (local_call_abstraction_models S Γ x payload min _).mpr ⟨r,effect,comp_refl _⟩

theorem unused_value_with_body_models
    (S : List SemanticSignature) (Γ : List (Binding s)) (rhs body : Expr s)
    (isVal : rhs.isValue = true)
    (pure : Yulang.I144.C690.LetComposition.CanPurify S Γ rhs)
    (hasType : ∃ a, Typing S Γ rhs a) (out : Computation) :
    Typing S Γ (.letE rhs body) out ↔ Typing S (.poly rhs Γ :: Γ) body out := by
  obtain ⟨a,h⟩ := hasType
  exact Yulang.I144.C690.LetComposition.fixed_capture_value_let S Γ rhs body isVal pure
    ⟨a.1,pure a h⟩ out

end Yulang.I146.C698.Shared.Assembly
