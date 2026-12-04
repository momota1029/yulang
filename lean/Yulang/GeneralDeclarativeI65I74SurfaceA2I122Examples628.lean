import Yulang.GeneralDeclarativeI65I74SurfaceA2I122Complete628
import Yulang.GeneralDeclarativeI65I74SurfaceA2I122Controls628

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122.Fixtures

theorem frozen_target_holds_on_both_original_files :
    (∃ w, ExactWire fDefault claim defaultOrigin w ∧
      checkOriginal defaultText.toUTF8 12 claim w = true) ∧
    (∃ w, ExactWire fExplicit claim explicitOrigin w ∧
      checkOriginal explicitText.toUTF8 12 claim w = true) :=
  both_real_sources_apply_to_fixed_target scoped_canonical_projection_defaults_holds628

theorem absent_authored_evidence_refuses_every_report {bytes : ByteArray} {q : Nat} {f : Document}
    (lex : Canonical bytes q f) (bad : ∀ c a, ¬ Authored f c a) :
    ∀ c w, checkOriginal bytes q c w = false := by
  intro c w
  cases check : checkOriginal bytes q c w with
  | false => rfl
  | true =>
    obtain ⟨other,a,same,auth,_⟩ := scoped_projection_defaults_reverse bytes q c w check
    have original := canonical_source_decodes lex
    have decoded := canonical_source_decodes same
    have eq : other = f := Option.some.inj (decoded.symm.trans original)
    exact False.elim (bad c a (eq ▸ auth))

theorem undeclared_projection_refuses_every_report :
    ∀ c w, checkOriginal missingText.toUTF8 12 c w = false :=
  absent_authored_evidence_refuses_every_report missing_canonical
    undeclared_projection_has_no_authored_witness

theorem mismatched_explicit_body_refuses_every_report :
    ∀ c w, checkOriginal mismatchText.toUTF8 12 c w = false :=
  absent_authored_evidence_refuses_every_report mismatch_canonical
    mismatched_explicit_body_has_no_authored_witness

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122.Fixtures
