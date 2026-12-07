import Yulang.I143OuterSymbolic689

/-! Exact raw shallow typing for arbitrary request and handler
signatures in this body. Family alignment fences the public parametric
fragment, not every derivable typing of the raw expression. In
particular resuming the continuation re-introduces the request row. -/
namespace Yulang.I143.C689.ShallowBoundary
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

open TwoIndexSend (body lambda)

def mixedMinimum (sendKey : Nat) (A B : Ty) : Computation :=
  pure (Common.arrow B rowEmpty A (row sendKey))

theorem body_exact (S : List SemanticSignature) (request handler sendKey handleKey : Nat) (A B : Ty)
    (sendFound : S[request]? = some (FixedSend.sig sendKey A))
    (handleFound : S[handler]? = some (FixedSend.sig handleKey B)) (X out : Computation) :
    Typing S [.mono X] (body request handler) out ↔
      Comp.le Common.model X (pure B) ∧ Comp.le Common.model (FixedSend.requested sendKey A) out := by
  constructor
  · intro h
    change Typing S [.mono X] (.handler .all handler (IndexedGroundSend.action request) (.var 0) FixedSend.arm) out at h
    obtain ⟨s,hit',_,input,returned,act,ret,arms⟩ := (Typing.handler_iff _ _ _ _ _ _ _ _).mp h
    obtain rfl := Option.some.inj (hit'.symm.trans handleFound)
    have base := IndexedGroundSend.action_lower S request sendKey A sendFound _ input act
    obtain ⟨armResult,applied,upper,rows⟩ := arms (fun _ => .top)
    have constraints := IndexedGroundSend.arm_bounds S B X input armResult applied
    have right := ((CommonEffectUniversalArms.union_le_iff _ _ _).mp upper).2
    exact ⟨constraints.1,⟨Common.subtype_trans base.1 (Common.subtype_trans constraints.2.1 right),
      fun p seen => rows p (Or.inr (Or.inr (constraints.2.2 p (base.2 p seen))))⟩⟩
  · rintro ⟨canCall,above⟩
    change Typing S [.mono X] (.handler .all handler (IndexedGroundSend.action request) (.var 0) FixedSend.arm) out
    refine .handler (signature := FixedSend.sig handleKey B) (input := FixedSend.requested sendKey A)
      (returned := pure A) (operated := fun _ => FixedSend.requested sendKey A) handleFound rfl
      (IndexedGroundSend.action_typed S request sendKey A _ sendFound) (.var rfl (.mono (comp_refl _))) ?_ ?_ ?_
    · intro _
      refine .app (a := pure B) (b := FixedSend.requested sendKey A) (ef := rowEmpty)
        (.var rfl (.mono (comp_refl _))) (.var rfl (.mono canCall)) ?_
      exact ⟨Common.subtype_refl _,fun _ h => h.elim False.elim id⟩
    · intro _
      exact (CommonEffectUniversalArms.union_le_iff _ _ _).mpr ⟨above.1,above.1⟩
    · intro _ p h
      rcases h with res | ret | op
      · exact above.2 p res.1
      · exact False.elim ret
      · exact above.2 p op

theorem lambda_exact (S : List SemanticSignature) (request handler sendKey handleKey : Nat) (A B : Ty)
    (sendFound : S[request]? = some (FixedSend.sig sendKey A))
    (handleFound : S[handler]? = some (FixedSend.sig handleKey B)) (out : Computation) :
    Typing S [] (lambda request handler) out ↔ Comp.le Common.model (mixedMinimum sendKey A B) out := by
  constructor
  · intro h
    cases h with
    | lam applied ends =>
      have bound := (body_exact S request handler sendKey handleKey A B sendFound handleFound _ _).mp applied
      have v := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
        ⟨bound.1.1,bound.1.2,bound.2.1,bound.2.2⟩
      exact ⟨Common.subtype_trans v ends.1,Common.rowEmpty_le _⟩
  · intro h
    exact .lam ((body_exact S request handler sendKey handleKey A B sendFound handleFound _ _).mpr ⟨comp_refl _,comp_refl _⟩) h


def pureMinimum (A B : Ty) : Computation := pure (Common.arrow B rowEmpty A rowEmpty)

theorem cannot_hide_row (key : Nat) (A B : Ty) :
    ¬ Comp.le Common.model (mixedMinimum key A B) (pureMinimum A B) := by
  intro sub
  have h := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp sub.1
  have occurs : row key (key,[0]) := ⟨Directed.raw key,List.mem_cons_self,rfl⟩
  exact h.2.2.2 _ occurs

theorem cannot_return_pure (i : SymbolicEntry.Input n) (p : OuterSymbolic.Export n)
    (h : OuterSymbolic.infer (s := s) (.family i) = .symbolic p) (v : Fin n → Ty) :
    ¬ SymbolicTyping.TypingAt i v (pureMinimum (v p.template.result) (v p.template.parameter)) := by
  intro typed
  obtain ⟨r,shape⟩ := (OuterSymbolic.return_exact i p).mp h
  have sub := (OuterSymbolic.source_scheme_exact i p h v _).mp typed
  rw [shape,OuterSymbolic.same_comp] at sub
  exact cannot_hide_row p.evidence.active.declaration _ _ sub

end Yulang.I143.C689.ShallowBoundary
