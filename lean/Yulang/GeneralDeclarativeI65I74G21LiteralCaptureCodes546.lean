import Yulang.GeneralDeclarativeI65I74G21ActualSharedPlaceCheck546

namespace Yulang.G21OriginalKind535.FixedEffect545
open Yulang.G21OriginalKind535.SharedPlace546
open Core.PresenceGeneration (TyTerm)
open Inference (Base)
open CommonNominalFullCarrier (Ty)

abbrev LiteralArrowCode := ArrowViewCode Base Common.Occurrence

def literalBaseMeaning (b : Base) : Ty := .base b

theorem literal_base_codes_have_distinct_actual_type_representations
    (a b : Base) (eq : literalBaseMeaning a = literalBaseMeaning b) : a = b :=
  CommonNominalSyntax.Layer.base.inj eq

def literalCaptureCode (k : CapturedArrow) (i o : List Common.Occurrence) : Option LiteralArrowCode :=
  match k.domain,k.codomain with
  | .base a,.base b => some ⟨k.tag,k.name,a,b,⟨i,o⟩⟩
  | _,_ => none

theorem literal_capture_code_is_the_actual_source_value_when_its_fixed_rows_match
    (k : CapturedArrow) (seed : AuthoredAssignment541) (i o : List Common.Occurrence)
    (f : Rows) (written : k.assigns seed f)
    (input : f 0 = fun x => x ∈ i) (output : f 1 = fun x => x ∈ o)
    (v : LiteralArrowCode) (read : literalCaptureCode k i o = some v) :
    encodeActualFiniteArrow literalBaseMeaning v.meaning = authoredCanonicalValue540 seed k.before := by
  unfold literalCaptureCode at read
  split at read
  · rename_i a b da db
    cases Option.some.inj read
    change (⟨k.tag,k.name,[.inl (CommonNominalFullCarrier.arrow (.base a)
      (fun x => x ∈ i) (.base b) (fun x => x ∈ o))]⟩ :
        GeneralDeclarativeWitnessDeclaredState357.Value) =
      ⟨k.tag,k.name,[.inl (seed k.valueName).1]⟩
    rw [← input,← output,written,da,db]
    rfl
  · cases read

def codeWrittenCaptureAt (k : CapturedArrow) (table : List (List Common.Occurrence)) (off : Nat) :
    Option LiteralArrowCode :=
  literalCaptureCode k (table[off]?.getD []) (table[off+1]?.getD [])

theorem written_capture_slot_codes_are_certified_by_the_fixed_effect_evidence
    (k : CapturedArrow) (seed : AuthoredAssignment541) (t : List (List Common.Occurrence))
    (off : Nat) (fits : k.assigns seed (fun n => supportRows t (off+n)))
    (v : LiteralArrowCode) (read : codeWrittenCaptureAt k t off = some v) :
    encodeActualFiniteArrow literalBaseMeaning v.meaning = authoredCanonicalValue540 seed k.before :=
  literal_capture_code_is_the_actual_source_value_when_its_fixed_rows_match
    k seed _ _ _ fits rfl rfl v read

end Yulang.G21OriginalKind535.FixedEffect545
