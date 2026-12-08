import Yulang.I144FiniteArmCoverC694

namespace Yulang.I144.C694.FiniteCover
open Core.PresenceGeneration (Comp)
open CommonEffectRecursiveSource (Binding Typing SemanticSignature Expr)
open CommonEffectOutputWeakening (typing_weaken)
open CommonEffectRequestGeneration (Computation Permission)
open C690.HandlerComposition (operation returns joinArms)
open Yulang.I141.C675 (Resolved)

def frame (d : SemanticSignature) (active returned : Computation) : Computation :=
  (returned.1,Common.rowJoin (CommonSignedRows.commonResidual [d.key] active.2) returned.2)

theorem frame_below (d : SemanticSignature) (a r op out : Computation)
    (h : Comp.le Common.model (joinArms d a r op) out) :
    Comp.le Common.model (frame d a r) out :=
  ⟨Common.subtype_trans (fun _ => CommonFinite.producerLe_union_left _ _) h.1,
    fun j q => h.2 j (q.elim Or.inl (fun r => Or.inr (Or.inl r)))⟩

theorem arm_below (d : SemanticSignature) (a r op out : Computation)
    (h : Comp.le Common.model (joinArms d a r op) out) :
    Comp.le Common.model op out :=
  ⟨Common.subtype_trans (fun _ => CommonFinite.producerLe_union_right _ _) h.1,
    fun j q => h.2 j (Or.inr (Or.inr q))⟩

theorem common_target_bounds (d : SemanticSignature) (a r out : Computation)
    (h : Comp.le Common.model (frame d a r) out) :
    Comp.le Common.model (joinArms d a r out) out :=
  ⟨(Common.common_union_is_join _ _ _).mpr ⟨h.1,Common.subtype_refl _⟩,
    fun j q => q.elim (fun left => h.2 j (Or.inl left))
      (fun rr => rr.elim (fun fromRet => h.2 j (Or.inr fromRet)) id)⟩

theorem handler_common_target (S : List SemanticSignature) (Γ : List (Binding s))
    (perm : Permission) (op : Nat) (a b c : Expr s) (d : SemanticSignature) (out : Computation)
    (found : S[op]? = some d) (allowed : perm.allows d.key = true) :
    Typing S Γ (.handler perm op a b c) out ↔
      ∃ act ret, Typing S Γ a act ∧ Typing S (returns Γ act) b ret ∧
        Comp.le Common.model (frame d act ret) out ∧
        ∀ l, Typing S (operation Γ d l act) c out := by
  constructor
  · intro typed
    obtain ⟨original,hit,_,act,ret,ta,tr,arms⟩ := (Typing.handler_iff _ _ _ _ _ _ _ _).mp typed
    have eq : original = d := Option.some.inj (hit.symm.trans found)
    subst original
    refine ⟨act,ret,ta,tr,?_,?_⟩
    · obtain ⟨w,_,value,row⟩ := arms (fun _ => .bottom)
      exact frame_below d act ret w out ⟨value,row⟩
    · intro l
      obtain ⟨w,wt,value,row⟩ := arms l
      exact typing_weaken wt out (arm_below d act ret w out ⟨value,row⟩)
  · rintro ⟨act,ret,ta,tr,h,arms⟩
    let bound := common_target_bounds d act ret out h
    exact .handler (operated := fun _ => out) found allowed ta tr arms
      (fun _ => bound.1) (fun _ => bound.2)

end Yulang.I144.C694.FiniteCover
