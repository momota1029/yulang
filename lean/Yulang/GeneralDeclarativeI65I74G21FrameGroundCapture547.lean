import Yulang.GeneralDeclarativeI65I74G21FrameGroundPayload547
import Yulang.GeneralDeclarativeI65I74G21GroundCaptureCodes546

namespace Yulang.G21OriginalKind535.FixedEffect545
open Yulang.G21OriginalKind535.SharedPlace546

def frameGroundCapture (lookup : Nat → Option GroundPayloadCode) (k : CapturedArrow)
    (table : List (List Common.Occurrence)) (off : Nat) : Option GroundArrowCode := do
  let left ← readFrameGroundPayload lookup k.domain
  let right ← readFrameGroundPayload lookup k.codomain
  pure ⟨k.tag,k.name,left,right,⟨table[off]?.getD [],table[off+1]?.getD []⟩⟩

theorem a_ground_code_with_certified_parameters_matches_the_actual_captured_value
    (lookup : Nat → Option GroundPayloadCode) (k : CapturedArrow) (seed : AuthoredAssignment541)
    (cert : groundedValueFrame lookup seed) (table : List (List Common.Occurrence)) (off : Nat)
    (written : k.assigns seed (fun n => supportRows table (off+n)))
    (v : GroundArrowCode) (got : frameGroundCapture lookup k table off = some v) :
    encodeActualFiniteArrow GroundPayloadCode.meaning v.meaning = authoredCanonicalValue540 seed k.before := by
  unfold frameGroundCapture at got
  obtain ⟨a,readA,tail⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨b,readB,done⟩ := Option.bind_eq_some_iff.mp tail
  cases Option.some.inj done
  change (⟨k.tag,k.name,[.inl (CommonNominalFullCarrier.arrow a.meaning
    (supportRows table off) b.meaning (supportRows table (off+1)))]⟩ :
      GeneralDeclarativeWitnessDeclaredState357.Value) =
    ⟨k.tag,k.name,[.inl (seed k.valueName).1]⟩
  have same : remainValues seed seed := fun _ => rfl
  rw [written,certified_codes_for_written_variables_survive_original_row_replacement
    lookup cert same k.domain a readA,certified_codes_for_written_variables_survive_original_row_replacement
    lookup cert same k.codomain b readB]
  rfl

theorem without_variable_evidence_the_existing_ground_reader_is_unchanged
    (t : Core.PresenceGeneration.TyTerm Nat) :
    readFrameGroundPayload (fun _ => none) t = readGroundPayload t := by
  induction t with
  | pair a b ha hb => simp [readFrameGroundPayload,readGroundPayload,ha,hb]
  | _ => rfl

theorem frame_capture_reader_reduces_to_the_original_ground_reader_when_no_variables_are_supplied
    (k : CapturedArrow) (tab : List (List Common.Occurrence)) (off : Nat) :
    frameGroundCapture (fun _ => none) k tab off = groundCaptureCode k tab off := by
  simp [frameGroundCapture,groundCaptureCode,without_variable_evidence_the_existing_ground_reader_is_unchanged]

end Yulang.G21OriginalKind535.FixedEffect545
