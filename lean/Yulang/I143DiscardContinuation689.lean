import Yulang.I143PendingInterval689

/-! Control that changes the actual operation arm: it returns the
payload and never invokes the continuation. In the matched-handler
case the latent row is now genuinely empty. No display convention is
used to disguise the difference. -/
namespace Yulang.I143.C689.DiscardContinuation
open Yulang.I143.C687
open Yulang.I143.C688
open Common (Ty Row rowEmpty rowLe Subtype)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Expr Binding Typing SemanticSignature)
open C679.LetEta (pure comp_refl)
open C679.PurePairLet (mono_var)
open Core.PresenceGeneration (Comp)
open C680.FreeAxisFamily (row residual_empty)

def arm : Expr 1 := .var 0
def body (request handler : Nat) : Expr 1 :=
  .handler .all handler (IndexedGroundSend.action request) (.var 0) arm
def lambda (request handler : Nat) : Expr 1 := .lam (body request handler)

def residual (sendKey handleKey : Nat) : Row := CommonSignedRows.commonResidual [handleKey] (row sendKey)
def bodyMinimum (sendKey handleKey : Nat) (A : Ty) : Computation :=
  (.union A (.base .unit),residual sendKey handleKey)

def minimum (sendKey handleKey : Nat) (A : Ty) : Computation :=
  pure (Comp.arrow Common.model LiteralResume.anyInput (bodyMinimum sendKey handleKey A))

theorem body_exact (S : List SemanticSignature) (request handler sendKey handleKey : Nat) (A B : Ty)
    (rq : S[request]? = some (FixedSend.sig sendKey A)) (hd : S[handler]? = some (FixedSend.sig handleKey B))
    (X out : Computation) :
    Typing S [.mono X] (body request handler) out ↔
    Comp.le Common.model (bodyMinimum sendKey handleKey A) out := by
  constructor
  · intro ht
    change Typing S [.mono X] (.handler .all handler (IndexedGroundSend.action request) (.var 0) (.var 0)) out at ht
    obtain ⟨sig,hit,_,input,ret,act,returned,arms⟩ := (Typing.handler_iff _ _ _ _ _ _ _ _).mp ht
    obtain rfl := Option.some.inj (hit.symm.trans hd)
    have lower := IndexedGroundSend.action_lower S request sendKey A rq _ input act
    have retLower := (mono_var (i := 0) rfl).mp returned
    obtain ⟨operated,armTyped,joined,rows⟩ := arms (fun _ => .top)
    have armLower := (mono_var (i := 0) rfl).mp armTyped
    have both := (CommonEffectUniversalArms.union_le_iff _ _ _).mp joined
    refine ⟨(CommonEffectUniversalArms.union_le_iff _ _ _).mpr
      ⟨Common.subtype_trans lower.1 (Common.subtype_trans retLower.1 both.1),
        Common.subtype_trans armLower.1 both.2⟩,?_⟩
    intro p present
    exact rows p (Or.inl ⟨lower.2 p present.1,present.2⟩)
  · intro above
    change Typing S [.mono X] (.handler .all handler (IndexedGroundSend.action request) (.var 0) (.var 0)) out
    refine .handler (signature := FixedSend.sig handleKey B) (input := FixedSend.requested sendKey A)
      (returned := pure A) (operated := fun _ => pure (.base .unit)) hd rfl
      (IndexedGroundSend.action_typed S request sendKey A _ rq) (.var rfl (.mono (comp_refl _))) ?_ ?_ ?_
    · intro _
      exact .var rfl (.mono (comp_refl _))
    · intro _
      exact above.1
    · intro _ p r
      exact r.elim (above.2 p) (fun rest => rest.elim False.elim False.elim)

theorem lambda_exact (S : List SemanticSignature) (request handler sendKey handleKey : Nat) (A B : Ty)
    (rq : S[request]? = some (FixedSend.sig sendKey A)) (hd : S[handler]? = some (FixedSend.sig handleKey B))
    (out : Computation) :
    Typing S [] (lambda request handler) out ↔ Comp.le Common.model (minimum sendKey handleKey A) out := by
  constructor
  · intro h
    cases h with
    | lam applied ends =>
      rename_i X Y
      have b := (body_exact S request handler sendKey handleKey A B rq hd _ _).mp applied
      have v : Subtype (minimum sendKey handleKey A).1 (Comp.arrow Common.model X Y) :=
        (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
          ⟨CommonEffectTypeNormalisation.subtype_top _,fun _ _ => trivial,b.1,b.2⟩
      exact ⟨Common.subtype_trans v ends.1,Common.rowEmpty_le _⟩
  · intro sub
    exact .lam ((body_exact S request handler sendKey handleKey A B rq hd _ _).mpr (comp_refl _)) sub

def displayedPure (A : Ty) : Computation :=
  pure (Common.arrow LiteralResume.anyInput.1 LiteralResume.anyInput.2
    (.union A (.base .unit)) rowEmpty)

theorem matched_pure (S : List SemanticSignature) (request handler key : Nat) (A : Ty)
    (rq : S[request]? = some (FixedSend.sig key A)) (hd : S[handler]? = some (FixedSend.sig key A)) :
    Typing S [] (lambda request handler) (displayedPure A) := by
  apply (lambda_exact S request handler key key A A rq hd _).mpr
  exact ⟨(Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
    ⟨Common.subtype_refl _,Common.rowLe_refl _,Common.subtype_refl _,fun p seen =>
      False.elim (residual_empty key p seen)⟩,Common.rowEmpty_le _⟩

end Yulang.I143.C689.DiscardContinuation
