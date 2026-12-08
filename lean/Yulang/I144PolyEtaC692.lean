import Yulang.I144NestedInhabitationC692

/-! A forwarding lambda stored at a generalized binding has exactly the
captured lambda's computation typings, even with arbitrary ambient
bindings, captures, result subtyping and signed evaluation rows. -/
namespace Yulang.I144.C692.PolyEta
open CommonEffectRecursiveSource (Expr Typing Binding BindingTyping SemanticSignature)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open C690.FamilySemantics (le_trans)
open C690.CaptureTransport (typing_refines Env)
open Yulang.I143.C679.LetEta (pure comp_refl)

def forward (s : Nat) (slot : Nat) : Expr s := .lam (.app (.var (slot+1)) (.var 0))

theorem forward_body (S : List SemanticSignature) (cap Γ : List (Binding s)) (body : Expr s) (slot : Nat)
    (found : Γ[slot]? = some (.poly (.lam body) cap)) (a out : Computation) :
    Typing S (.mono a :: Γ) (.app (.var (slot+1)) (.var 0)) out ↔
      Typing S (.mono a :: cap) body out := by
  constructor
  · intro t
    obtain ⟨ad,ret,er,funTyped,argTyped,callUp⟩ := (Typing.app_iff _ _ _ _ _).mp t
    obtain ⟨fb, fSeen, fTyped⟩ := (Typing.var_iff _ _ _ _).mp funTyped
    obtain ⟨xb, xSeen, xTyped⟩ := (Typing.var_iff _ _ _ _).mp argTyped
    change Γ[slot]? = some fb at fSeen
    rw [found] at fSeen
    change some (.mono a) = some xb at xSeen
    obtain rfl := Option.some.inj fSeen.symm
    obtain rfl := Option.some.inj xSeen.symm
    have down : Comp.le Common.model a ad := (BindingTyping.mono_iff _ _ _).mp xTyped
    have pureFn := ((BindingTyping.poly_iff _ _ _ _).mp fTyped).1
    obtain ⟨ta,tr,inner,up⟩ := (Typing.lam_iff _ _ _ _).mp pureFn
    have arrow := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp up.1
    have argDown : Comp.le Common.model ad ta := ⟨arrow.1,arrow.2.1⟩
    have retUp : Comp.le Common.model tr ret := ⟨arrow.2.2.1,arrow.2.2.2⟩
    have narrowed := typing_refines inner (.cons (.mono (le_trans _ _ _ down argDown)) (Env.same cap))
    have retOut : Comp.le Common.model ret out := ⟨callUp.1,fun k h => callUp.2 k (.inr h)⟩
    exact Yulang.I143.C687.Subsumption.typing narrowed (le_trans _ _ _ retUp retOut)
  · intro t
    have source : Typing S cap (.lam body) (pure (Comp.arrow Common.model a out)) :=
      .lam (a := a) t (comp_refl _)
    have fn : Typing S (.mono a :: Γ) (.var (slot+1)) (pure (Comp.arrow Common.model a out)) :=
      .var found (.poly source (Common.rowEmpty_le _))
    have arg : Typing S (.mono a :: Γ) (.var 0) a := .var rfl (.mono (comp_refl _))
    exact .app fn arg ⟨Common.subtype_refl _,fun _ h => h.elim False.elim id⟩

theorem all_typings (S : List SemanticSignature) (cap Γ : List (Binding s)) (body : Expr s) (slot : Nat)
    (found : Γ[slot]? = some (.poly (.lam body) cap)) (out : Computation) :
    Typing S Γ (forward s slot) out ↔ Typing S cap (.lam body) out := by
  unfold forward
  rw [Typing.lam_iff, Typing.lam_iff]
  exact exists_congr fun a => exists_congr fun b => and_congr (forward_body S cap Γ body slot found a b) Iff.rfl

theorem binding_typings (S : List SemanticSignature) (cap Γ : List (Binding s)) (body : Expr s) (slot : Nat)
    (found : Γ[slot]? = some (.poly (.lam body) cap)) (out : Computation) :
    BindingTyping S (.poly (forward s slot) Γ) out ↔
      BindingTyping S (.poly (.lam body) cap) out :=
  (BindingTyping.poly_iff _ _ _ _).trans
    ((and_congr (all_typings S cap Γ body slot found _) Iff.rfl).trans (BindingTyping.poly_iff _ _ _ _).symm)

end Yulang.I144.C692.PolyEta
