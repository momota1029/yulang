import Yulang.I144BindingConstructorsC690

/-! A shallow handler can be typed using the principal computation of its
action, regardless of the widened action originally chosen in a
derivation. The continuation retains that same result and signed row;
the source operation's locals are still quantified in the original
scope. This is a general compositional rule, not an AST recognizer. -/
namespace Yulang.I144.C690.HandlerComposition
open Common (Ty Row rowJoin rowLe)
open CommonEffectRecursiveSource (Expr Typing Binding SemanticSignature)
open CommonEffectRequestGeneration (Computation Permission)
open Core.PresenceGeneration (Comp)
open Yulang.I143.C679.LetEta (pure comp_refl)
open LetComposition (Minimum)
open CaptureTransport (Env Bind typing_refines)

def returns (Γ : List (Binding s)) (a : Computation) : List (Binding s) :=
  .mono (pure a.1) :: Γ

def operation (Γ : List (Binding s)) (d : SemanticSignature)
    (locals : Fin d.locals → Ty) (a : Computation) : List (Binding s) :=
  .mono (pure (d.input locals)) ::
  .mono (pure (Comp.arrow Common.model (pure (d.output locals)) a)) :: Γ

def joinArms (d : SemanticSignature) (a ret op : Computation) : Computation :=
  (.union ret.1 op.1,rowJoin (CommonSignedRows.commonResidual [d.key] a.2) (rowJoin ret.2 op.2))

theorem return_transport (Γ : List (Binding s)) (a b : Computation)
    (below : Comp.le Common.model a b) : Env S (returns Γ b) (returns Γ a) :=
  .cons (.mono ⟨below.1,Common.rowEmpty_le _⟩) (Env.same _)

theorem operation_transport (Γ : List (Binding s)) (d : SemanticSignature)
    (locals : Fin d.locals → Ty) (a b : Computation)
    (below : Comp.le Common.model a b) : Env S (operation Γ d locals b) (operation Γ d locals a) := by
  refine .cons (.same _) (.cons (.mono ⟨?_,Common.rowEmpty_le _⟩) (Env.same _))
  exact (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
    ⟨Common.subtype_refl _,Common.rowLe_refl _,below.1,below.2⟩

theorem residual_mono (keys : List Nat) (r q : Row) (incl : rowLe r q) :
    rowLe (CommonSignedRows.commonResidual keys r) (CommonSignedRows.commonResidual keys q) :=
  fun k h => ⟨incl k h.1,h.2⟩

theorem canonical_action (S : List SemanticSignature) (Γ : List (Binding s))
    (perm : Permission) (op : Nat) (d : SemanticSignature)
    (found : S[op]? = some d) (allowed : perm.allows d.key = true)
    (act ret branch : Expr s) (a out : Computation) (least : Minimum S Γ act a) :
    Typing S Γ (.handler perm op act ret branch) out ↔
      ∃ returned, Typing S (returns Γ a) ret returned ∧
        ∀ locals, ∃ arm, Typing S (operation Γ d locals a) branch arm ∧
          Comp.le Common.model (joinArms d a returned arm) out := by
  rw [Typing.handler_iff]
  constructor
  · rintro ⟨sig,hit,_,b,returned,actTyped,retTyped,arms⟩
    have same : sig = d := Option.some.inj (hit.symm.trans found)
    subst sig
    have min := (least b).mp actTyped
    refine ⟨returned,typing_refines retTyped (return_transport Γ a b min),?_⟩
    intro locals
    obtain ⟨arm,typed,values,rows⟩ := arms locals
    refine ⟨arm,typing_refines typed (operation_transport Γ d locals a b min),values,?_⟩
    intro k member
    exact rows k (member.elim (fun h => .inl (residual_mono _ _ _ min.2 k h)) Or.inr)
  · rintro ⟨returned,retTyped,arms⟩
    refine ⟨d,found,allowed,a,returned,(least _).mpr (comp_refl _),retTyped,?_⟩
    intro locals
    obtain ⟨arm,typed,bounds⟩ := arms locals
    exact ⟨arm,typed,bounds.1,bounds.2⟩

theorem arm_minima (S : List SemanticSignature) (Γ : List (Binding s))
    (perm : Permission) (op : Nat) (d : SemanticSignature)
    (found : S[op]? = some d) (allowed : perm.allows d.key = true)
    (act ret branch : Expr s) (a r out : Computation)
    (u : (Fin d.locals → Ty) → Computation)
    (leastAction : Minimum S Γ act a) (leastRet : Minimum S (returns Γ a) ret r)
    (leastOp : ∀ locals, Minimum S (operation Γ d locals a) branch (u locals)) :
    Typing S Γ (.handler perm op act ret branch) out ↔
      ∀ locals, Comp.le Common.model (joinArms d a r (u locals)) out := by
  rw [canonical_action S Γ perm op d found allowed act ret branch a out leastAction]
  constructor
  · rintro ⟨returned,retTyped,arms⟩ locals
    obtain ⟨arm,armTyped,bounds⟩ := arms locals
    have rt := (leastRet _).mp retTyped
    have atArm := (leastOp locals _).mp armTyped
    refine FamilySemantics.le_trans _ (joinArms d a returned arm) _ ?_ bounds
    exact ⟨Common.common_union_mono rt.1 atArm.1,
      fun k member => member.elim Or.inl (fun arms => Or.inr
        (arms.elim (fun h => .inl (rt.2 k h)) (fun h => .inr (atArm.2 k h))))⟩
  · intro bounds
    exact ⟨r,(leastRet _).mpr (comp_refl _),fun locals =>
      ⟨u locals,(leastOp locals _).mpr (comp_refl _),bounds locals⟩⟩

end Yulang.I144.C690.HandlerComposition
