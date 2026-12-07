import Yulang.I143DeclarationRelocation689

/-! A real arm mutation replaces the captured outer argument by a
literal. This creates a lower bound on the invariant argument; it does
not justify a valuation-free solved scheme over arbitrary types. -/
namespace Yulang.I143.C689.LiteralResume
open Yulang.I143.C687
open Yulang.I143.C688
open Common (Ty rowEmpty rowLe Subtype)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Expr Binding Typing SemanticSignature)
open C679.LetEta (pure comp_refl)
open C679.PurePairLet (mono_var)
open Core.PresenceGeneration (Comp)
open C680.FreeAxisFamily (row)
open Yulang.Inference (Base)

def arm (lit : Base) : Expr 1 := .app (.var 1) (.lit lit)
def body (request handler : Nat) (lit : Base) : Expr 1 :=
  .handler .all handler (IndexedGroundSend.action request) (.var 0) (arm lit)
def lambda (request handler : Nat) (lit : Base) : Expr 1 := .lam (body request handler lit)

def anyInput : Computation := (.top,fun _ => True)
def minimum (key : Nat) (result : Ty) : Computation :=
  pure (Common.arrow anyInput.1 anyInput.2 result (row key))

theorem argument_lower (S : List SemanticSignature) (B : Ty) (X act out : Computation)
    (lit : Base) (h : Typing S (FixedSend.armEnv B X act) (arm lit) out) :
    Subtype (.base lit) B ∧ Comp.le Common.model act out := by
  cases h with
  | app f v r =>
    rename_i domain codomain latent
    have hf := (mono_var (i := 1) rfl).mp f
    have dirs := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp hf.1
    have hb : Subtype (.base lit) domain.1 := by
      cases v with
      | lit below => exact below.1
    exact ⟨Common.subtype_trans hb dirs.1,
      ⟨Common.subtype_trans dirs.2.2.1 r.1,
        fun p input => r.2 p (Or.inr (dirs.2.2.2 p input))⟩⟩

theorem body_exact (S : List SemanticSignature) (request handler sendKey handleKey : Nat)
    (A B : Ty) (sendFound : S[request]? = some (FixedSend.sig sendKey A))
    (handleFound : S[handler]? = some (FixedSend.sig handleKey B)) (X out : Computation)
    (lit : Base) :
    Typing S [.mono X] (body request handler lit) out ↔
      Subtype (.base lit) B ∧ Comp.le Common.model (FixedSend.requested sendKey A) out := by
  constructor
  · intro h
    change Typing S [.mono X] (.handler .all handler (IndexedGroundSend.action request) (.var 0) (arm lit)) out at h
    obtain ⟨sig,found,_,input,returned,act,ret,arms⟩ := (Typing.handler_iff _ _ _ _ _ _ _ _).mp h
    obtain rfl := Option.some.inj (found.symm.trans handleFound)
    have base := IndexedGroundSend.action_lower S request sendKey A sendFound _ input act
    obtain ⟨result,applied,upper,rows⟩ := arms (fun _ => .top)
    have lower := argument_lower S B X input result lit applied
    have right := ((CommonEffectUniversalArms.union_le_iff _ _ _).mp upper).2
    exact ⟨lower.1,⟨Common.subtype_trans base.1 (Common.subtype_trans lower.2.1 right),
      fun p seen => rows p (Or.inr (Or.inr (lower.2.2 p (base.2 p seen))))⟩⟩
  · rintro ⟨allowed,above⟩
    change Typing S [.mono X] (.handler .all handler (IndexedGroundSend.action request) (.var 0) (arm lit)) out
    refine .handler (signature := FixedSend.sig handleKey B) (input := FixedSend.requested sendKey A)
      (returned := pure A) (operated := fun _ => FixedSend.requested sendKey A) handleFound rfl
      (IndexedGroundSend.action_typed S request sendKey A _ sendFound) (.var rfl (.mono (comp_refl _))) ?_ ?_ ?_
    · intro _
      refine .app (a := pure B) (b := FixedSend.requested sendKey A) (ef := rowEmpty)
        (.var rfl (.mono (comp_refl _))) (.lit ⟨allowed,Common.rowEmpty_le _⟩) ?_
      exact ⟨Common.subtype_refl _,fun _ h => h.elim False.elim id⟩
    · intro _
      exact (CommonEffectUniversalArms.union_le_iff _ _ _).mpr ⟨above.1,above.1⟩
    · intro _ p h
      rcases h with residual | ret | opt
      · exact above.2 p residual.1
      · exact False.elim ret
      · exact above.2 p opt

theorem lambda_exact (S : List SemanticSignature) (request handler sendKey handleKey : Nat)
    (A B : Ty) (sendFound : S[request]? = some (FixedSend.sig sendKey A))
    (handleFound : S[handler]? = some (FixedSend.sig handleKey B)) (lit : Base) (out : Computation) :
    Typing S [] (lambda request handler lit) out ↔
      Subtype (.base lit) B ∧ Comp.le Common.model (minimum sendKey A) out := by
  constructor
  · intro h
    cases h with
    | lam applied ends =>
      rename_i X Y
      have bound := (body_exact S request handler sendKey handleKey A B sendFound handleFound _ _ lit).mp applied
      have v : Subtype (minimum sendKey A).1 (Comp.arrow Common.model X Y) := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
        ⟨CommonEffectTypeNormalisation.subtype_top _,fun _ _ => trivial,bound.2.1,bound.2.2⟩
      exact ⟨bound.1,⟨Common.subtype_trans v ends.1,Common.rowEmpty_le _⟩⟩
  · rintro ⟨allowed,h⟩
    exact .lam ((body_exact S request handler sendKey handleKey A B sendFound handleFound _ _ lit).mpr
      ⟨allowed,comp_refl _⟩) h

end Yulang.I143.C689.LiteralResume
