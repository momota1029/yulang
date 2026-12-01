import Yulang.GeneralDeclarativeI65I74G21GroundPayloadCode546

/-! A value-syntax variable is readable only when the caller supplies a code
certified by the existing value frame. Row replacement does not manufacture
this evidence or change the represented value. -/
namespace Yulang.G21OriginalKind535.FixedEffect545
open Core.PresenceGeneration (TyTerm)

def readFrameGroundPayload (lookup : Nat → Option GroundPayloadCode) :
    TyTerm Nat → Option GroundPayloadCode
  | .var n => lookup n
  | .base b => some (.base b)
  | .pair a b => do
    let x ← readFrameGroundPayload lookup a
    let y ← readFrameGroundPayload lookup b
    pure (.pair x y)
  | _ => none

def groundedValueFrame (lookup : Nat → Option GroundPayloadCode) (seed : AuthoredAssignment541) : Prop :=
  ∀ n code, lookup n = some code → code.meaning = (seed n).1

theorem certified_codes_for_written_variables_survive_original_row_replacement
    (lookup : Nat → Option GroundPayloadCode) {seed m : AuthoredAssignment541}
    (cert : groundedValueFrame lookup seed) (same : remainValues seed m)
    (t : TyTerm Nat) (code : GroundPayloadCode)
    (read : readFrameGroundPayload lookup t = some code) :
    t.eval CommonNominalFullCarrier.model m = code.meaning := by
  induction t generalizing code with
  | var n => exact (same n).symm.trans ((cert n code read).symm)
  | base b =>
    cases Option.some.inj read
    rfl
  | pair a b ha hb =>
    change (do let x ← readFrameGroundPayload lookup a
               let y ← readFrameGroundPayload lookup b
               pure (.pair x y)) = some code at read
    obtain ⟨x,first,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨y,last,done⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj done
    change CommonNominalFullCarrier.model.pair (a.eval CommonNominalFullCarrier.model m)
      (b.eval CommonNominalFullCarrier.model m) = (GroundPayloadCode.pair x y).meaning
    rw [ha x first,hb y last]
    rfl
  | _ => cases read

theorem no_value_frame_code_means_no_written_variable_code (lookup : Nat → Option GroundPayloadCode)
    (n : Nat) (missing : lookup n = none) :
    readFrameGroundPayload lookup (.var n) = none := missing

end Yulang.G21OriginalKind535.FixedEffect545
