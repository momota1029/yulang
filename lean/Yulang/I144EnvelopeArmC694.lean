import Yulang.I144DirectionalEnvelopeC694

namespace Yulang.I144.C694.Envelope
open CommonEffectDeclarationInterpretation (interpret)
open CommonEffectRequestGeneration (Declaration localEnv Computation Permission)
open CommonEffectRecursiveSource (Binding Typing SemanticSignature)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C679.LetEta (pure)
open C690.HandlerComposition (operation)

def abstractPayload (d : Declaration Empty) : Common.Ty := eval (hull true d.input)
def abstractDomain (d : Declaration Empty) : Common.Ty := eval (hull false d.output)

def abstractOperation (Γ : List (Binding s)) (d : Declaration Empty)
    (input : Computation) : List (Binding s) :=
  .mono (pure (abstractPayload d)) ::
  .mono (pure (Comp.arrow Common.model (pure (abstractDomain d)) input)) :: Γ

theorem local_rows (locals : Fin n → Common.Ty) (x : Empty ⊕ Fin n) :
    (localEnv Empty.elim locals x).2 = Common.rowEmpty := by
  cases x with
  | inl empty => exact empty.elim
  | inr i => rfl

theorem payload_upper (d : Declaration Empty) (l : Fin d.locals → Common.Ty) :
    Common.Subtype ((interpret Empty.elim d).input l) (abstractPayload d) :=
  direction_hull d.input (localEnv Empty.elim l) (local_rows l) true

theorem domain_lower (d : Declaration Empty) (l : Fin d.locals → Common.Ty) :
    Common.Subtype (abstractDomain d) ((interpret Empty.elim d).output l) :=
  direction_hull d.output (localEnv Empty.elim l) (local_rows l) false

theorem abstract_refines (S : List SemanticSignature) (Γ : List (Binding s))
    (d : Declaration Empty) (input : Computation) (locals : Fin d.locals → Common.Ty) :
    C690.CaptureTransport.Env S (abstractOperation Γ d input)
      (operation Γ (interpret Empty.elim d) locals input) :=
  .cons (.mono ⟨payload_upper d locals,Common.rowLe_refl _⟩)
    (.cons (.mono ⟨(Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
      ⟨domain_lower d locals,Common.rowLe_refl _,Common.subtype_refl _,Common.rowLe_refl _⟩,
      Common.rowLe_refl _⟩)
      (C690.CaptureTransport.Env.same Γ))

theorem all_local_typings (S : List SemanticSignature) (Γ : List (Binding s))
    (d : Declaration Empty) (input : Computation) (body : Resolved s) (out : Computation)
    (once : Typing S (abstractOperation Γ d input) body.embed out) :
    ∀ l, Typing S (operation Γ (interpret Empty.elim d) l input) body.embed out :=
  fun l => C690.CaptureTransport.typing_refines once (abstract_refines S Γ d input l)

theorem abstract_handler_sound (S : List SemanticSignature) (Γ : List (Binding s))
    (d : Declaration Empty) (perm : Permission) (op : Nat)
    (hit : S[op]? = some (interpret Empty.elim d)) (allowed : perm.allows d.key = true)
    (a b c : Resolved s) (action returned operated : Computation)
    (pre : Typing S Γ a.embed action)
    (ret : Typing S (C690.HandlerComposition.returns Γ action) b.embed returned)
    (arm : Typing S (abstractOperation Γ d action) c.embed operated) :
    Typing S Γ (Resolved.handler perm op a b c).embed
      (C690.HandlerComposition.joinArms (interpret Empty.elim d) action returned operated) :=
  .handler (operated := fun _ => operated) hit allowed pre ret (all_local_typings S Γ d action c operated arm)
    (fun _ => Common.subtype_refl _) (fun _ => Common.rowLe_refl _)

end Yulang.I144.C694.Envelope
