import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Readback599

/-! The two source-ingress audit outcomes are not solver outcomes. A
file that is not canonical for this verifier is not claimed unparseable. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2

open SurfaceA2Goal594
open S1 S1.File596 S1.Frame597

theorem recover_lexical_transfer_none_iff_no_authored_file {b : ByteArray} :
    recoverLexicalTransfer b = none ↔ ¬∃ f : File, AuthoredFile b f := by
  constructor
  · intro none h
    obtain ⟨f,auth⟩ := h
    let witness : LexicalTransfer := ⟨f,rowFrames f.rows,expectedRawOrder f⟩
    have lex : recoverLexicalTransfer b = some witness :=
      recoverLexicalTransfer_iff_original_reference.mpr ⟨auth,rfl,rfl⟩
    rw [none] at lex
    contradiction
  · intro no
    cases h : recoverLexicalTransfer b with
    | none => rfl
    | some t => exact False.elim (no ⟨t.file,(recoverLexicalTransfer_iff_original_reference.mp h).1⟩)

private theorem audit_record_is_neither_ingress_error (p r : Prefix) :
    auditWrittenRecord p r ≠ .notCanonical ∧ auditWrittenRecord p r ≠ .notCall := by
  unfold auditWrittenRecord
  cases firstDifferentField p r <;> simp

theorem original_audit_reports_not_canonical_iff_scoped_file_absent
    {b : ByteArray} {q : Nat} {p : Prefix} :
    auditOriginalPrefix b q p = .notCanonical ↔ ¬ ∃ f : File, AuthoredFile b f := by
  rw [←recover_lexical_transfer_none_iff_no_authored_file]
  cases h : recoverLexicalTransfer b with
  | none => simp [auditOriginalPrefix,h]
  | some t =>
    cases pos : t.file.rows[q]? with
    | none => simp [auditOriginalPrefix,h,pos]
    | some s =>
      cases tag : s.value <;> simp [auditOriginalPrefix,h,pos,tag]
      exact (audit_record_is_neither_ingress_error _ _).1

theorem original_audit_reports_not_call_iff_exact_file_has_no_call_at_ordinal
    {b : ByteArray} {q : Nat} {p : Prefix} :
    auditOriginalPrefix b q p = .notCall ↔
      ∃ f : File, AuthoredFile b f ∧ ∀ c : Call, ¬CallAt f q c := by
  constructor
  · intro hit
    cases h : recoverLexicalTransfer b with
    | none => simp [auditOriginalPrefix,h] at hit
    | some t =>
      refine ⟨t.file,(recoverLexicalTransfer_iff_original_reference.mp h).1,?_⟩
      intro c call
      unfold CallAt atStmt at call
      cases pos : t.file.rows[q]? with
      | none => simp [pos] at call
      | some s =>
        have tag : s.value = .call c := by
          simpa only [pos,Option.map_some,Option.some.injEq] using call
        rw [show auditOriginalPrefix b q p = auditWrittenRecord p
            (writtenPrefixRecord t.file q c s) by simp [auditOriginalPrefix,h,pos,tag]] at hit
        exact (audit_record_is_neither_ingress_error _ _).2 hit
  · rintro ⟨f,auth,nocall⟩
    let t : LexicalTransfer := ⟨f,rowFrames f.rows,expectedRawOrder f⟩
    have got : recoverLexicalTransfer b = some t :=
      recoverLexicalTransfer_iff_original_reference.mpr ⟨auth,rfl,rfl⟩
    cases pos : t.file.rows[q]? with
    | none => simp [auditOriginalPrefix,got,pos]
    | some s =>
      cases tag : s.value <;> simp [auditOriginalPrefix,got,pos,tag]
      next c =>
        exact False.elim (nocall c (by simp [CallAt,atStmt,show f.rows[q]? = some s from pos,tag]))

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2
