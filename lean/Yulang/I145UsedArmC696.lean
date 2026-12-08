import Yulang.I145ScopeAgreementC696
import Yulang.I145OperationExtremeC696

namespace Yulang.I145.C696.Operation
open Yulang.I144
open Yulang.I144.C693
open CommonEffectRecursiveSource (Typing Binding BindingTyping BindingLookup SemanticSignature)
open CommonEffectRequestGeneration (Declaration Computation)
open C690.HandlerComposition (operation)
open C690.CaptureTransport (Env typing_refines)
open C690.FamilySemantics (le_trans)
open Core.PresenceGeneration (Comp)
open Common (Ty)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C679.LetEta (pure comp_refl)
open C693.GroundSchema (declaration)

def usedSigns (d : Declaration Empty) (u : Uses) (j : Fin d.locals) : Signs :=
  (if u.payload then writtenSigns j d.input else .zero).join
    (if u.resume then (writtenSigns j d.output).flip else .zero)

def chooseLocals (d : Declaration Empty) (u : Uses) : Fin d.locals → Ty :=
  actualExtreme (usedSigns d u)

theorem used_one_sided (d : Declaration Empty) (arm : Resolved s) (check : allowedArm d arm = true) :
    ∀ j, (usedSigns d (boundUses 0 1 arm) j).oneSided = true := by
  intro j
  have every := List.all_eq_true.mp check j (List.mem_finRange j)
  exact (Bool.and_eq_true_iff.mp every).1

def payloadAt (d : Declaration Empty) (l : Fin d.locals → Ty) : Computation :=
  pure ((sig d).input l)

def continuationAt (d : Declaration Empty) (a : Computation) (l : Fin d.locals → Ty) : Computation :=
  pure (Comp.arrow Common.model (pure ((sig d).output l)) a)

theorem payload_refines (d : Declaration Empty) (u : Uses) (l : Fin d.locals → Ty)
    (well : ∀ j, (usedSigns d u j).oneSided = true) (yes : u.payload = true) :
    Comp.le Common.model (payloadAt d l) (payloadAt d (chooseLocals d u)) := by
  have transfer := actual_extreme_order (usedSigns d u) well l
  have order : OrderBy (fun j => writtenSigns j d.input) l (chooseLocals d u) :=
    by simpa only [chooseLocals,usedSigns,yes,ite_true] using order_join_left transfer
  exact ⟨signed_type_monotonicity d.input _ _ order,Common.rowLe_refl _⟩

theorem continuation_refines (d : Declaration Empty) (u : Uses) (l : Fin d.locals → Ty)
    (well : ∀ j, (usedSigns d u j).oneSided = true) (yes : u.resume = true) (act : Computation) :
    Comp.le Common.model (continuationAt d act l) (continuationAt d act (chooseLocals d u)) := by
  have transfer := actual_extreme_order (usedSigns d u) well l
  have order : OrderBy (fun j => (writtenSigns j d.output).flip) l (chooseLocals d u) :=
    by simpa only [chooseLocals,usedSigns,yes,ite_true] using order_join_right transfer
  exact ⟨(Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
    ⟨signed_type_monotonicity d.output _ _ (order_flip order),Common.rowLe_refl _,
      Common.subtype_refl _,Common.rowLe_refl _⟩,Common.rowLe_refl _⟩

def retainWhen (use : Bool) (old fresh : Computation) : Computation :=
  if use then fresh else old

theorem selected_below {flag : Bool} {old fresh : Computation}
    (need : flag = true → Comp.le Common.model fresh old) :
    Comp.le Common.model (retainWhen flag old fresh) old := by
  cases h : flag
  · exact comp_refl _
  · exact need h

def mid (d : Declaration Empty) (u : Uses) (act : Computation) (l : Fin d.locals → Ty)
    (Γ : List (Binding s)) : List (Binding s) :=
  .mono (retainWhen u.payload (payloadAt d (chooseLocals d u)) (payloadAt d l)) ::
    .mono (retainWhen u.resume (continuationAt d act (chooseLocals d u)) (continuationAt d act l)) :: Γ

theorem mid_refines (d : Declaration Empty) (u : Uses) (act : Computation)
    (l : Fin d.locals → Ty) (S : List SemanticSignature) (Γ : List (Binding s))
    (well : ∀ j, (usedSigns d u j).oneSided = true) :
    Env S (operation Γ (sig d) (chooseLocals d u) act) (mid d u act l Γ) :=
  .cons (.mono (selected_below (payload_refines d u l well)))
    (.cons (.mono (selected_below (fun yes => continuation_refines d u l well yes act))) (Env.same Γ))

theorem mid_agrees (d : Declaration Empty) (u : Uses) (act : Computation)
    (l : Fin d.locals → Ty) (S : List SemanticSignature) (Γ : List (Binding s)) :
    MaskedScope.Agree S (Scope.mask u.payload u.resume 0) (mid d u act l Γ)
      (operation Γ (sig d) l act) := by
  intro j used c
  cases j with
  | zero =>
    have h : u.payload = true := by simpa [Scope.mask] using used
    simp only [mid,retainWhen,h,ite_true,operation,payloadAt,BindingLookup,List.getElem?_cons_zero]
  | succ j =>
    cases j with
    | zero =>
      have h : u.resume = true := by simpa [Scope.mask] using used
      simp only [mid,retainWhen,h,ite_true,operation,continuationAt,BindingLookup,
        List.getElem?_cons_zero,List.getElem?_cons_succ]
    | succ j => rfl

theorem selected_observation (d : Declaration Empty) (u : Uses) (act : Computation)
    (l : Fin d.locals → Ty) (S : List SemanticSignature) (Γ : List (Binding s))
    (well : ∀ j, (usedSigns d u j).oneSided = true) :
    C694.RelayRefinement.Observe S (Scope.mask u.payload u.resume 0)
      (operation Γ (sig d) (chooseLocals d u) act) (operation Γ (sig d) l act) := by
  intro j used c h
  cases j with
  | zero =>
    have use : u.payload = true := by simpa [Scope.mask] using used
    have t : BindingTyping (scopes := s) S (.mono (payloadAt d (chooseLocals d u))) c := by simpa [BindingLookup,operation,payloadAt] using h
    have m := (BindingTyping.mono_iff _ _ _).mp t
    exact ⟨_,rfl,.mono (le_trans _ _ _ (payload_refines d u l well use) m)⟩
  | succ j =>
    cases j with
    | zero =>
      have use : u.resume = true := by simpa [Scope.mask] using used
      have t : BindingTyping (scopes := s) S (.mono (continuationAt d act (chooseLocals d u))) c := by
        simpa [BindingLookup,operation,continuationAt] using h
      have m := (BindingTyping.mono_iff _ _ _).mp t
      exact ⟨_,rfl,.mono (le_trans _ _ _ (continuation_refines d u l well use act) m)⟩
    | succ j => exact h

end Yulang.I145.C696.Operation
