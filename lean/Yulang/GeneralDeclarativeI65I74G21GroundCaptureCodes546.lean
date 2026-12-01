import Yulang.GeneralDeclarativeI65I74G21GroundPayloadCode546

namespace Yulang.G21OriginalKind535.FixedEffect545
open Yulang.G21OriginalKind535.SharedPlace546

abbrev GroundArrowCode := ArrowViewCode GroundPayloadCode Common.Occurrence

def groundCaptureCode (k : CapturedArrow) (table : List (List Common.Occurrence)) (off : Nat) :
    Option GroundArrowCode := do
  let left ← readGroundPayload k.domain
  let right ← readGroundPayload k.codomain
  pure ⟨k.tag,k.name,left,right,⟨table[off]?.getD [],table[off+1]?.getD []⟩⟩

theorem a_ground_capture_code_preserves_actual_nested_type_and_finite_effect_fields
    (k : CapturedArrow) (seed : AuthoredAssignment541) (table : List (List Common.Occurrence))
    (off : Nat) (written : k.assigns seed (fun n => supportRows table (off+n)))
    (v : GroundArrowCode) (got : groundCaptureCode k table off = some v) :
    encodeActualFiniteArrow GroundPayloadCode.meaning v.meaning = authoredCanonicalValue540 seed k.before := by
  unfold groundCaptureCode at got
  obtain ⟨a,readA,tail⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨b,readB,done⟩ := Option.bind_eq_some_iff.mp tail
  cases Option.some.inj done
  change (⟨k.tag,k.name,[.inl (CommonNominalFullCarrier.arrow a.meaning
    (supportRows table off) b.meaning (supportRows table (off+1)))]⟩ :
      GeneralDeclarativeWitnessDeclaredState357.Value) =
    ⟨k.tag,k.name,[.inl (seed k.valueName).1]⟩
  rw [written,a_supported_ground_payload_is_exact_for_every_actual_assignment k.domain a readA seed,
    a_supported_ground_payload_is_exact_for_every_actual_assignment k.codomain b readB seed]
  rfl

end Yulang.G21OriginalKind535.FixedEffect545
