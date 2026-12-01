import Yulang.GeneralDeclarativeI65I74G21ReadSharedCapturedPlaces546

/-! Supported written halves. The two type-independence proofs are precisely
the ones the existing single-pair reader already demands. -/
namespace Yulang.G21OriginalKind535.FixedEffect545
open Core.PresenceGeneration (TyTerm RowTerm)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal)

structure CaptureHeader where
  place : Nat
  tag : Nat
  name : Nat
  deriving DecidableEq, Repr

inductive WrittenCaptureHalf where
  | before (header : CaptureHeader) (binder : Nat)
  | after (header : CaptureHeader) (a : TyTerm Nat) (r : RowTerm Nat)
      (b : TyTerm Nat) (s : RowTerm Nat)
      (ha : valueHasNoWrittenRowVariables543 a = true) (hb : valueHasNoWrittenRowVariables543 b = true)

def WrittenCaptureHalf.header : WrittenCaptureHalf → CaptureHeader
  | .before k _ | .after k .. => k

def WrittenCaptureHalf.isBefore : WrittenCaptureHalf → Bool
  | .before .. => true
  | .after .. => false

def WrittenCaptureHalf.view : WrittenCaptureHalf → AuthoredNominal
  | .before k n => ⟨k.place,k.tag,k.name,[.value (.var n)]⟩
  | .after k a r b s _ _ => ⟨k.place,k.tag,k.name,[.value (.arrow a r b s)]⟩

def readWrittenCaptureHalf : AuthoredNominal → Option WrittenCaptureHalf
  | ⟨p,t,n,[.value (.var v)]⟩ => some (.before ⟨p,t,n⟩ v)
  | ⟨p,t,n,[.value (.arrow a r b s)]⟩ =>
    if independence : valueHasNoWrittenRowVariables543 a = true ∧ valueHasNoWrittenRowVariables543 b = true then
      some (.after ⟨p,t,n⟩ a r b s independence.1 independence.2)
    else none
  | _ => none

theorem every_read_half_renders_the_exact_original_view {v : AuthoredNominal} {a : WrittenCaptureHalf}
    (got : readWrittenCaptureHalf v = some a) : a.view = v := by
  unfold readWrittenCaptureHalf at got
  split at got
  · cases Option.some.inj got
    rfl
  · split at got
    · cases Option.some.inj got
      rfl
    · cases got
  · cases got

theorem every_supported_half_can_be_recovered_from_its_own_written_view
    (a : WrittenCaptureHalf) : readWrittenCaptureHalf a.view = some a := by
  cases a with
  | before k n => rfl
  | after k a r b s ha hb =>
    simp [WrittenCaptureHalf.view,readWrittenCaptureHalf,ha,hb]

end Yulang.G21OriginalKind535.FixedEffect545
