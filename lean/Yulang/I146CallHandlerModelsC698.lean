import Yulang.I146CallbackSliceC698
import Yulang.I145UnknownCallC698

/-! Invert ordinary application and independent handler typing without
placing the chosen action result into the program input. -/
namespace Yulang.I146.C698.Shared

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation Permission)
open CommonEffectRecursiveSource (Typing Binding Expr SemanticSignature)
open Common CommonSignedRows
open Yulang.I145.C697.Arrow (fnValue evalRows rows_mono)
open Yulang.I145.C697.ExactCall (constrain_to_argument)
open Yulang.I144.C690.HandlerComposition (returns operation return_transport operation_transport residual_mono)
open Yulang.I144.C690.CaptureTransport (typing_refines)
open Yulang.I144.C690.LetComposition (Minimum)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I143.C679.PurePairLet (mono_var)

theorem exact_call_shape {S : List SemanticSignature} {Γ : List (Binding s)}
    {f x : Expr s} {F X : Computation} (fn : Minimum S Γ f F) (arg : Minimum S Γ x X)
    (out : Computation) :
    Typing S Γ (.app f x) out ↔
      ∃ a, Common.Subtype F.1 (Comp.arrow model X a) ∧
        Comp.le model (evalRows F.2 a) out := by
  rw [Typing.app_iff]
  constructor
  · rintro ⟨dom,ret,row,f0,x0,upper⟩
    obtain ⟨a,fx,applied,bound⟩ := (constrain_to_argument F X out).mp
      ⟨dom,ret,row,(fn _).mp f0,(arg _).mp x0,upper⟩
    exact ⟨a,applied.1,le_trans _ _ _ (rows_mono applied.2 (comp_refl _)) bound⟩
  · rintro ⟨a,applied,bound⟩
    exact ⟨X,a,F.2,(fn _).mpr ⟨applied,rowLe_refl _⟩,(arg _).mpr (comp_refl _),bound⟩

theorem call_handler_minimum_family {S : List SemanticSignature} {Γ : List (Binding s)}
    {f x ret arm : Expr s} {F X : Computation}
    (perm : Permission) (op : Nat) (signature : SemanticSignature)
    (found : S[op]? = some signature) (allowed : perm.allows signature.key = true)
    (fn : Minimum S Γ f F) (arg : Minimum S Γ x X)
    (retValue armValue : Computation → Computation)
    (retExact : ∀ r, Minimum S (returns Γ r) ret (retValue r))
    (armExact : ∀ (r : Computation) (locals : Fin signature.locals → Ty),
      Minimum S (operation Γ signature locals r) arm (armValue r))
    (out : Computation) :
    Typing S Γ (.handler perm op (.app f x) ret arm) out ↔
      ∃ a, Subtype F.1 (Comp.arrow model X a) ∧
        Comp.le model (Yulang.I144.C690.HandlerComposition.joinArms signature
          (evalRows F.2 a) (retValue (evalRows F.2 a)) (armValue (evalRows F.2 a))) out := by
  rw [Typing.handler_iff]
  constructor
  · rintro ⟨d,atOp,_,action,returned,call,gotRet,gotArms⟩
    have same : d = signature := Option.some.inj (atOp.symm.trans found)
    subst d
    obtain ⟨a,applyTo,bound⟩ := (exact_call_shape fn arg action).mp call
    let r := evalRows F.2 a
    have retFloor := (retExact r _).mp (typing_refines gotRet (return_transport Γ r action bound))
    let locals : Fin signature.locals → Ty := fun _ => .base .unit
    obtain ⟨receiver,rx,wide,ec⟩ := gotArms locals
    have armFloor := (armExact r locals _).mp
      (typing_refines rx (operation_transport Γ signature locals r action bound))
    refine ⟨a,applyTo,Common.subtype_trans (Common.common_union_mono retFloor.1 armFloor.1) wide,?_⟩
    intro j h
    apply ec j
    exact h.imp (residual_mono _ _ _ bound.2 j) (fun both => both.imp (retFloor.2 j) (armFloor.2 j))
  · rintro ⟨a,applyTo,result⟩
    let r := evalRows F.2 a
    refine ⟨signature,found,allowed,r,retValue r,
      (exact_call_shape fn arg _).mpr ⟨a,applyTo,comp_refl _⟩,
      (retExact r _).mpr (comp_refl _),?_⟩
    intro locals
    exact ⟨armValue r,(armExact r locals _).mpr (comp_refl _),result.1,result.2⟩

theorem return_relay_handler {S : List SemanticSignature} {Γ : List (Binding s)}
    {callee payload : Expr s} {F X : Computation} (permission : Permission) (index : Nat)
    (signature : SemanticSignature) (look : S[index]? = some signature)
    (allowed : permission.allows signature.key = true)
    (fn : Minimum S Γ callee F) (arg : Minimum S Γ payload X) (b : Inference.Base)
    (out : Computation) :
    Typing S Γ (.handler permission index (.app callee payload) (.var 0) (.lit b)) out ↔
      ∃ a, Subtype F.1 (Comp.arrow model X a) ∧
        Comp.le model (.union a.1 (.base b),commonResidual [signature.key] (rowJoin F.2 a.2)) out := by
  refine (call_handler_minimum_family permission index signature look allowed fn arg
    (fun r => pure r.1) (fun _ => pure (.base b)) ?_ ?_ out).trans ?_
  · intro r q
    exact mono_var rfl
  · intro _ _ q
    exact Typing.lit_iff _ _ _ _
  · refine exists_congr fun a => and_congr Iff.rfl ?_
    unfold Yulang.I144.C690.HandlerComposition.joinArms
    change Comp.le model (.union a.1 (.base b),
      rowJoin (commonResidual [signature.key] (rowJoin F.2 a.2)) (rowJoin rowEmpty rowEmpty)) out ↔ _
    simp only [Yulang.I145.C697.Emitter.join_empty_right]

end Yulang.I146.C698.Shared
