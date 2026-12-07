import Yulang.I143GroundProfile688

/-! The resolved request and handler need not share the numeric table
slot. This theorem reasons about the original source with two indices,
using the two signature lookups in an arbitrary ambient table. -/
namespace Yulang.I143.C689.TwoIndexSend
open Yulang.I143.C687
open Yulang.I143.C688
open Common (Ty Row rowLe rowEmpty)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Expr Binding Typing SemanticSignature)
open C679.LetEta (pure comp_refl)
open C679.PurePairLet (mono_var)
open Core.PresenceGeneration (Comp)
open C680.FreeAxisFamily (row residual_empty)
open Yulang.I142.C677 (Declarative infer)

def body (request handler : Nat) : Expr 1 := .handler .all handler (IndexedGroundSend.action request) (.var 0) FixedSend.arm
def lambda (request handler : Nat) : Expr 1 := .lam (body request handler)

theorem body_exact (S : List SemanticSignature) (request handler key : Nat) (A : Ty)
    (sendFound : S[request]? = some (FixedSend.sig key A))
    (handleFound : S[handler]? = some (FixedSend.sig key A)) (X out : Computation) :
    Typing S [.mono X] (body request handler) out ↔
      Comp.le Common.model X (pure A) ∧ Comp.le Common.model (FixedSend.requested key A) out := by
  constructor
  · intro h
    change Typing S [.mono X] (.handler .all handler (IndexedGroundSend.action request) (.var 0) FixedSend.arm) out at h
    obtain ⟨s,hit',_,input,returned,act,ret,arms⟩ := (Typing.handler_iff _ _ _ _ _ _ _ _).mp h
    obtain rfl := Option.some.inj (hit'.symm.trans handleFound)
    have base := IndexedGroundSend.action_lower S request key A sendFound _ input act
    obtain ⟨armResult,applied,upper,rows⟩ := arms (fun _ => .top)
    have constraints := IndexedGroundSend.arm_bounds S A X input armResult applied
    have right := ((CommonEffectUniversalArms.union_le_iff _ _ _).mp upper).2
    exact ⟨constraints.1,⟨Common.subtype_trans base.1 (Common.subtype_trans constraints.2.1 right),
      fun p seen => rows p (Or.inr (Or.inr (constraints.2.2 p (base.2 p seen))))⟩⟩
  · rintro ⟨canCall,above⟩
    change Typing S [.mono X] (.handler .all handler (IndexedGroundSend.action request) (.var 0) FixedSend.arm) out
    refine .handler (signature := FixedSend.sig key A) (input := FixedSend.requested key A)
      (returned := pure A) (operated := fun _ => FixedSend.requested key A) handleFound rfl
      (IndexedGroundSend.action_typed S request key A _ sendFound) (.var rfl (.mono (comp_refl _))) ?_ ?_ ?_
    · intro _
      refine .app (a := pure A) (b := FixedSend.requested key A) (ef := rowEmpty)
        (.var rfl (.mono (comp_refl _))) (.var rfl (.mono canCall)) ?_
      exact ⟨Common.subtype_refl _,fun _ h => h.elim False.elim id⟩
    · intro _
      exact (CommonEffectUniversalArms.union_le_iff _ _ _).mpr ⟨above.1,above.1⟩
    · intro _ p h
      rcases h with res | ret | op
      · exact False.elim (residual_empty key p res)
      · exact False.elim ret
      · exact above.2 p op

theorem lambda_exact (S : List SemanticSignature) (request handler key : Nat) (A : Ty)
    (sendFound : S[request]? = some (FixedSend.sig key A))
    (handleFound : S[handler]? = some (FixedSend.sig key A)) (out : Computation) :
    Typing S [] (lambda request handler) out ↔ Comp.le Common.model (FixedSend.minimum key A) out := by
  constructor
  · intro h
    cases h with
    | lam applied ends =>
      have bound := (body_exact S request handler key A sendFound handleFound _ _).mp applied
      have v := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
        ⟨bound.1.1,bound.1.2,bound.2.1,bound.2.2⟩
      exact ⟨Common.subtype_trans v ends.1,Common.rowEmpty_le _⟩
  · intro h
    exact .lam ((body_exact S request handler key A sendFound handleFound _ _).mpr ⟨comp_refl _,comp_refl _⟩) h

end Yulang.I143.C689.TwoIndexSend
