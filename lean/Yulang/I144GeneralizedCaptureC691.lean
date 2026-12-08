import Yulang.I144OpenControlC691

/-! A generalized lambda need not have a single least computation. Retain
its captured bindings once and expose an independently chosen argument
instance at each use. This is a semantic handoff lemma, not a new solver. -/
namespace Yulang.I144.C691.GeneralizedCapture
open CommonEffectRecursiveSource (Expr Typing Binding BindingTyping SemanticSignature)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I143.C688
open Yulang.I143.C689
open C690.FamilySemantics (le_trans)

variable {table : List (SymbolicCenter.Ref n)} {e : Resolved 1}

def closure (arg result : Computation) : Computation := pure (Comp.arrow Common.model arg result)

def witness (q : OpenBody.Packet table (k+1) e) (v : Fin n → Common.Ty)
    (captured : Fin k → Computation) (arg : Computation) : Prop :=
  q.code.Holds v (Fin.cases arg captured)

def instantiate (q : OpenBody.Packet table (k+1) e) (v : Fin n → Common.Ty)
    (captured : Fin k → Computation) (arg : Computation) : Computation :=
  closure arg (q.code.read v (Fin.cases arg captured))

theorem lambda_exact (q : OpenBody.Packet table (k+1) e) (v : Fin n → Common.Ty)
    (captured : Fin k → Computation) (out : Computation) :
    Typing (SymbolicTyping.semantics table v) (OpenBody.bindings captured) (.lam e.embed) out ↔
      ∃ arg, witness q v captured arg ∧ Comp.le Common.model (instantiate q v captured arg) out := by
  apply C690.BindingConstructors.lambda_scheme _ _ _ _ _ _ _
  intro a b
  simpa only [OpenBody.bindings_push,witness] using q.exact v (Fin.cases a captured) b

theorem poly_exact (q : OpenBody.Packet table (k+1) e) (v : Fin n → Common.Ty)
    (captured : Fin k → Computation) (out : Computation) :
    BindingTyping (SymbolicTyping.semantics table v) (.poly (.lam e.embed) (OpenBody.bindings captured)) out ↔
      ∃ arg, witness q v captured arg ∧ Comp.le Common.model (instantiate q v captured arg) out := by
  rw [BindingTyping.poly_iff,lambda_exact q]
  constructor
  · rintro ⟨⟨arg,can,below⟩,row⟩
    exact ⟨arg,can,⟨below.1,row⟩⟩
  · rintro ⟨arg,can,below⟩
    exact ⟨⟨arg,can,⟨below.1,Common.rowEmpty_le _⟩⟩,below.2⟩

theorem fresh_uses {J : Type} (q : OpenBody.Packet table (k+1) e) (v : Fin n → Common.Ty)
    (captured : Fin k → Computation) (demand : J → Computation) :
    (∀ j, BindingTyping (SymbolicTyping.semantics table v) (.poly (.lam e.embed) (OpenBody.bindings captured)) (demand j)) ↔
    ∃ sample : J → Computation, ∀ j, witness q v captured (sample j) ∧
      Comp.le Common.model (instantiate q v captured (sample j)) (demand j) := by
  constructor
  · intro all
    let ex j := (poly_exact q v captured (demand j)).mp (all j)
    exact ⟨fun j => Classical.choose (ex j),fun j => Classical.choose_spec (ex j)⟩
  · rintro ⟨samples,valid⟩ j
    exact (poly_exact q v captured (demand j)).mpr ⟨samples j,valid j⟩

def identityType (b : Inference.Base) : Computation := closure (pure (.base b)) (pure (.base b))

theorem one_identity_instance_not_both (arg : Computation)
    (first : Comp.le Common.model (closure arg arg) (identityType .int))
    (second : Comp.le Common.model (closure arg arg) (identityType .bool)) : False := by
  have firstGuard := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp first.1
  have secondResult := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp second.1
  have wrong : Common.Subtype (.base .int) (.base .bool) := Common.subtype_trans firstGuard.1 secondResult.2.2.1
  exact (by decide : Inference.Base.int ≠ .bool) ((BaseOrder.base_iff _ _).mp wrong)

theorem identity_no_least (S : List SemanticSignature) (Γ : List (Binding s)) (out : Computation) :
    ¬ C690.LetComposition.Minimum S Γ (.lam (.var 0)) out := by
  intro all
  have h : Typing S Γ (.lam (.var 0)) out := (all _).mpr (comp_refl _)
  obtain ⟨arg,lower⟩ := (C690.BindingConstructors.identity_scheme _ _ _).mp h
  have allTypes (b : Inference.Base) : Comp.le Common.model out (identityType b) :=
    (all _).mp ((C690.BindingConstructors.identity_scheme _ _ _).mpr ⟨pure (.base b),comp_refl _⟩)
  exact one_identity_instance_not_both arg
    (le_trans _ _ _ lower (allTypes .int)) (le_trans _ _ _ lower (allTypes .bool))

def retainedPairBody : Resolved 1 := .pair (.var 0) (.var 1)

def retainedPairPacket : OpenBody.Packet C690.Controls.send.table 2 retainedPairBody :=
  (OpenBody.compile C690.Controls.send.table 2 retainedPairBody).get (by rfl)

theorem pair_closure_readback (v : Fin 1 → Common.Ty) (arg captured : Computation) :
    instantiate retainedPairPacket v (BoundLambda.env captured) arg =
      closure arg (C690.FamilySemantics.productComp arg captured) := rfl

theorem fresh_local_same_capture (v : Fin 1 → Common.Ty) (captured : Computation)
    (sample : J → Computation) :
    ∀ j, witness retainedPairPacket v (BoundLambda.env captured) (sample j) ∧
      Comp.le Common.model (instantiate retainedPairPacket v (BoundLambda.env captured) (sample j))
        (closure (sample j) (C690.FamilySemantics.productComp (sample j) captured)) := by
  intro j
  rw [pair_closure_readback]
  exact ⟨⟨trivial,trivial⟩,comp_refl _⟩

theorem captured_row_stays_in_latent_body (v : Fin 1 → Common.Ty) (captured arg : Computation)
    (p : Common.Occurrence) (used : captured.2 p) :
    (retainedPairPacket.code.read v (Fin.cases arg (BoundLambda.env captured))).2 p :=
  Or.inr used

end Yulang.I144.C691.GeneralizedCapture
