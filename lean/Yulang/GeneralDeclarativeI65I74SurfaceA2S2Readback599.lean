import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Checklist599

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2

open SurfaceA2Goal594
open SurfaceA1Goal570 (Located)
open S1 S1.File596 S1.Frame597

private theorem authored_file_unique_at_fixed_bytes {b : ByteArray} {f g : File}
    (hf : AuthoredFile b f) (hg : AuthoredFile b g) : f = g :=
  Option.some.inj ((authoredAssociatedDecoderComplete hf).symm.trans
    (authoredAssociatedDecoderComplete hg))

/-- Uniqueness fixes the original bytes and call index. The same
ordinary certificate need not distinguish different original bytes. -/
theorem accepted_reference_has_one_authored_file_call_and_anchor
    {b : ByteArray} {q : Nat} {p : Prefix}
    (hit : checkPrefix b q p = true) :
    ∃ (f : File) (c : Call) (s : Located Stmt),
      AuthoredFile b f ∧ f.rows[q]? = some s ∧ s.value = .call c ∧
      p = writtenPrefixRecord f q c s ∧
      ∀ (g : File) (d : Call) (r : Located Stmt),
        AuthoredFile b g → g.rows[q]? = some r → r.value = .call d →
        g = f ∧ d = c ∧ r = s := by
  obtain ⟨f,c,s,auth,loc,tag,stamp⟩ :=
    untrusted_prefix_certificate_iff_whole_written_reference.mp hit
  refine ⟨f,c,s,auth,loc,tag,stamp,?_⟩
  intro g d r ga atRow dTag
  have sameFile := authored_file_unique_at_fixed_bytes ga auth
  subst g
  have sameRow : r = s := Option.some.inj (atRow.symm.trans loc)
  subst r
  exact ⟨rfl,Stmt.call.inj (dTag.symm.trans tag),rfl⟩

theorem accepted_prefix_reads_every_ordered_equation_and_interval_exactly
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : Prefix}
    (auth : AuthoredFile b f) (call : CallAt f q c) (hit : checkPrefix b q p = true) :
    ∀ i : Nat,
      p.equations[i]? = (I116.authoredBaseRows f q c)[i]? ∧
      p.edges[i]? = (sourceEdges f q c)[i]? := by
  have ex := (original_check_iff_independent_exact_prefix auth call).mp hit
  intro i
  rw [ex.2.2.1,ex.2.2.2.1]
  exact ⟨rfl,rfl⟩

theorem original_field_audit_reports_exactly_the_first_disagreement_of_an_authored_call
    {b : ByteArray} {q : Nat} {p : Prefix} {k : PrefixField} :
    auditOriginalPrefix b q p = .differsAt k ↔
      ∃ (f : File) (c : Call) (s : Located Stmt),
        AuthoredFile b f ∧ f.rows[q]? = some s ∧ s.value = .call c ∧
        fieldDiffers p (writtenPrefixRecord f q c s) k ∧
        ∃ left right, orderedPrefixFields = left ++ k :: right ∧
          ∀ v ∈ left, !(fieldDiffers p (writtenPrefixRecord f q c s) v) := by
  constructor
  · intro h
    cases lex : recoverLexicalTransfer b with
    | none => simp [auditOriginalPrefix,lex] at h
    | some t =>
      cases pos : t.file.rows[q]? with
      | none => simp [auditOriginalPrefix,lex,pos] at h
      | some s =>
        cases tag : s.value <;> simp [auditOriginalPrefix,lex,pos,tag] at h
        next c =>
          have hit : firstDifferentField p (writtenPrefixRecord t.file q c s) = some k := by
            cases m : firstDifferentField p (writtenPrefixRecord t.file q c s) with
            | none => simp [auditWrittenRecord,m] at h
            | some v => simpa [auditWrittenRecord,m] using h
          exact ⟨t.file,c,s,(recoverLexicalTransfer_iff_original_reference.mp lex).1,pos,tag,
            first_different_field_iff_earlier_fields_all_agree.mp hit⟩
  · rintro ⟨f,c,s,auth,pos,tag,rest⟩
    let t : LexicalTransfer := ⟨f,rowFrames f.rows,expectedRawOrder f⟩
    have lex : recoverLexicalTransfer b = some t :=
      recoverLexicalTransfer_iff_original_reference.mpr ⟨auth,rfl,rfl⟩
    have loc : t.file.rows[q]? = some s := pos
    have selected := first_different_field_iff_earlier_fields_all_agree.mpr rest
    simp [auditOriginalPrefix,lex,loc,tag,auditWrittenRecord,t,selected]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2
