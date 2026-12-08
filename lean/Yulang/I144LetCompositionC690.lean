import Yulang.I144CaptureTransportC690

/-! Composition rules for the two ordinary let meanings. The generalized
let keeps the lexical environment at every use; purifying a RHS does
not replace that captured environment or make a computation pure. -/
namespace Yulang.I144.C690.LetComposition
open CommonEffectRecursiveSource (Expr Typing Binding BindingTyping SemanticSignature)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I143.C687.Subsumption (typing)

def Minimum (S : List SemanticSignature) (Γ : List (Binding s)) (e : Expr s) (x : Computation) : Prop :=
  ∀ out, Typing S Γ e out ↔ Comp.le Common.model x out

def CanPurify (S : List SemanticSignature) (Γ : List (Binding s)) (e : Expr s) : Prop :=
  ∀ out, Typing S Γ e out → Typing S Γ e (pure out.1)

theorem lambda_purifies (S : List SemanticSignature) (Γ : List (Binding s)) (body : Expr s) :
    CanPurify S Γ (.lam body) := by
  intro out t
  cases t with
  | lam inside below => exact .lam inside ⟨below.1,Common.rowEmpty_le _⟩

theorem fixed_capture_value_let (S : List SemanticSignature) (Γ : List (Binding s))
    (rhs body : Expr s) (value : rhs.isValue = true)
    (purifiable : CanPurify S Γ rhs) (somePure : ∃ a, Typing S Γ rhs (pure a))
    (out : Computation) :
    Typing S Γ (.letE rhs body) out ↔ Typing S (.poly rhs Γ :: Γ) body out := by
  constructor
  · intro t
    cases t with
    | letValue _ _ chosen => exact chosen
    | letComputed h1 h2 below =>
      have kept := CaptureTransport.typing_refines h2
        (.cons (.generalize (purifiable _ h1)) (CaptureTransport.Env.same _))
      exact typing kept ⟨below.1,fun k seen => below.2 k (Or.inr seen)⟩
  · intro h
    obtain ⟨_,known⟩ := somePure
    exact .letValue value known h

theorem computed_let_minimum (S : List SemanticSignature) (Γ : List (Binding s))
    (rhs body : Expr s) (notValue : rhs.isValue = false) (x y : Computation)
    (first : Minimum S Γ rhs x) (second : Minimum S (.mono (pure x.1) :: Γ) body y) :
    Minimum S Γ (.letE rhs body) (y.1,Common.rowJoin x.2 y.2) := by
  intro out
  rw [Typing.letComputed_iff _ _ _ _ _ notValue]
  constructor
  · rintro ⟨rhsResult,bodyResult,source,bodyTyped,above⟩
    have yx := (first _).mp source
    have used : Typing S (.mono (pure x.1) :: Γ) body bodyResult := CaptureTransport.typing_refines bodyTyped
      (.cons (.mono ⟨yx.1,Common.rowEmpty_le _⟩) (CaptureTransport.Env.same _))
    have result := (second _).mp used
    exact ⟨Common.subtype_trans result.1 above.1,fun k h => above.2 k
      (h.elim (fun seen => .inl (yx.2 k seen)) (fun seen => .inr (result.2 k seen)))⟩
  · intro bound
    exact ⟨x,y,(first _).mpr (comp_refl _),(second _).mpr (comp_refl _),bound⟩

theorem one_capture_two_uses (S : List SemanticSignature) (Γ : List (Binding s))
    (rhs : Expr s) (x y : Computation) :
    BindingTyping S (.poly rhs Γ) x ∧ BindingTyping S (.poly rhs Γ) y ↔
      Typing S Γ rhs (pure x.1) ∧ Typing S Γ rhs (pure y.1) := by
  constructor
  · rintro ⟨a,b⟩
    cases a with
    | poly first _ =>
      cases b with
      | poly second _ => exact ⟨first,second⟩
  · rintro ⟨a,b⟩
    exact ⟨.poly a (Common.rowEmpty_le _),.poly b (Common.rowEmpty_le _)⟩

end Yulang.I144.C690.LetComposition
