import Yulang.GeneralDeclarativeI65I74G21LiteralCaptureCodes546

namespace Yulang.G21OriginalKind535.FixedEffect545
open Core.PresenceGeneration (TyTerm)
open Inference (Base)
open CommonNominalFullCarrier (Ty)

inductive GroundPayloadCode where
  | base (b : Base)
  | pair (left right : GroundPayloadCode)
  deriving Repr, DecidableEq

def GroundPayloadCode.meaning : GroundPayloadCode → Ty
  | .base b => .base b
  | .pair a b => .pair (.node a.meaning) (.node b.meaning)

theorem grounded_payload_codes_are_injective_in_the_original_type_syntax
    (a b : GroundPayloadCode) (eq : a.meaning = b.meaning) : a = b := by
  induction a generalizing b with
  | base a =>
    cases b with
    | base b => exact congrArg GroundPayloadCode.base (CommonNominalSyntax.Layer.base.inj eq)
    | pair _ _ => cases eq
  | pair a c ha hc =>
    cases b with
    | base _ => cases eq
    | pair b d =>
      obtain ⟨first,last⟩ := CommonNominalSyntax.Layer.pair.inj eq
      rw [ha b (CommonNominalSyntax.State.node.inj first), hc d (CommonNominalSyntax.State.node.inj last)]

def readGroundPayload : TyTerm Nat → Option GroundPayloadCode
  | .base b => some (.base b)
  | .pair a b => do
    let x ← readGroundPayload a
    let y ← readGroundPayload b
    pure (.pair x y)
  | _ => none

theorem a_supported_ground_payload_is_exact_for_every_actual_assignment
    (t : TyTerm Nat) (code : GroundPayloadCode) (read : readGroundPayload t = some code) (m : AuthoredAssignment541) :
    t.eval CommonNominalFullCarrier.model m = code.meaning := by
  induction t generalizing code with
  | base b =>
    cases Option.some.inj read
    rfl
  | pair a b ha hb =>
    change (do let x ← readGroundPayload a; let y ← readGroundPayload b; pure (.pair x y)) = some code at read
    obtain ⟨x,first,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨y,last,done⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj done
    change CommonNominalFullCarrier.model.pair (a.eval CommonNominalFullCarrier.model m)
      (b.eval CommonNominalFullCarrier.model m) = (GroundPayloadCode.pair x y).meaning
    rw [ha x first,hb y last]
    rfl
  | _ => cases read

end Yulang.G21OriginalKind535.FixedEffect545
