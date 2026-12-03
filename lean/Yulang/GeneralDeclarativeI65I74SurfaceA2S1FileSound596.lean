import Yulang.GeneralDeclarativeI65I74SurfaceA2S1File596

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596

open SurfaceA2Goal594
open SurfaceA1Goal570 (Span Located)

theorem decodeText_iff (text : String) (f : File) :
    decodeText text = some f ↔
      f.text = text ∧ scanCandidate text = some f.rows ∧ SyntaxScope f := by
  unfold decodeText
  cases h : scanCandidate text with
  | none => simp
  | some rs =>
    change (if scopeCheck ⟨text,rs⟩ then some ⟨text,rs⟩ else none) = some f ↔
      f.text = text ∧ some rs = some f.rows ∧ SyntaxScope f
    constructor
    · intro hit
      split at hit
      · rename_i good
        have eq := Option.some.inj hit
        subst f
        exact ⟨rfl,rfl,good⟩
      · contradiction
    · rintro ⟨a,h,good⟩
      have rows := Option.some.inj h
      have eq : (⟨text,rs⟩ : File) = f := by cases f; simp_all
      subst f
      exact ite_eq_left good

theorem decoded_original_has_exact_text {bs : ByteArray} {f : File}
    (h : decodeOriginalAssociatedFile bs = some f) :
    bs = f.text.toByteArray ∧ SyntaxScope f := by
  unfold decodeOriginalAssociatedFile at h
  cases ht : String.fromUTF8? bs with
  | none => simp [ht] at h
  | some t =>
    have hit := (decodeText_iff t f).mp (by simpa [ht] using h)
    refine ⟨?_,hit.2.2⟩
    rw [hit.1]
    unfold String.fromUTF8? at ht
    split at ht
    · next valid =>
      have eq : String.ofByteArray bs valid = t := Option.some.inj ht
      exact congrArg String.toByteArray eq
    · contradiction

/-- A source-level reference, independent of any candidate table: exact raw
UTF-8 bytes, lexical and binding scope, and every complete statement recovered
at its original byte range. -/
def AuthoredFile (bs : ByteArray) (f : File) : Prop :=
  bs = f.text.toByteArray ∧ SyntaxScope f ∧
  ∀ (i : Nat) (row : Located Stmt), f.rows[i]? = some row →
    bs.extract row.span.startByte row.span.endByte = row.value.spell.toByteArray

theorem authoredAssociatedDecoderSound {bs : ByteArray} {f : File}
    (h : decodeOriginalAssociatedFile bs = some f) : AuthoredFile bs f := by
  obtain ⟨same,ok⟩ := decoded_original_has_exact_text h
  refine ⟨same,ok,?_⟩
  intro i row atRow
  obtain ⟨l,r,form,st,fin⟩ := scope_factors_original_row ok atRow
  rw [same,form,←st,fin,←st]
  exact extract_token l row.value.spell r

theorem authored_scope_has_exact_range {f : File} (h : SyntaxScope f) :
    AuthoredFile f.text.toByteArray f := by
  refine ⟨rfl,h,?_⟩
  intro i row atRow
  obtain ⟨l,r,form,st,fin⟩ := scope_factors_original_row h atRow
  rw [form,←st,fin,←st]
  exact extract_token l row.value.spell r

theorem exact_row_positions (start : Nat) (rs : List (Located Stmt))
    (h : readPositions start rs = true) :
    rs = makeRows start (rs.map Located.value) := by
  induction rs generalizing start with
  | nil => rfl
  | cons a tail ih =>
    simp only [readPositions,Bool.and_eq_true_iff,beq_iff_eq] at h
    obtain ⟨⟨st,fin⟩,next⟩ := h
    have loc : a.span = ⟨start,start+a.value.spell.utf8ByteSize⟩ := by
      cases k : a.span with
      | mk st0 fin0 =>
        rw [k] at st fin
        change st0 = start at st
        change fin0 = start + a.value.spell.utf8ByteSize at fin
        rw [st,fin]
    have rest := ih _ next
    cases a
    simp only [List.map_cons,makeRows,List.cons.injEq,Located.mk.injEq]
    exact ⟨⟨loc,True.intro⟩,rest⟩

theorem canonical_row_positions {f : File} (h : SyntaxScope f) :
    f.rows = makeRows 0 (f.rows.map Located.value) := by
  unfold SyntaxScope scopeCheck rowsRead at h
  simp only [Bool.and_eq_true_iff] at h
  exact exact_row_positions 0 f.rows h.1.2

theorem decoded_canonical_owner_positions {bs : ByteArray} {f : File}
    (h : decodeOriginalAssociatedFile bs = some f) :
    f.rows = makeRows 0 (f.rows.map Located.value) :=
  canonical_row_positions (decoded_original_has_exact_text h).2

theorem decoder_authors_following_local_origins {bs : ByteArray} {f : File}
    (h : decodeOriginalAssociatedFile bs = some f) {m : Mark}
    (o : SourceOrigin f m) :
    bs.extract m.span.startByte m.span.endByte = m.token.toByteArray := by
  obtain ⟨same,ok⟩ := decoded_original_has_exact_text h
  rw [same]
  exact source_origin_reads_original_bytes ok o

theorem decoder_certified_rhs_agrees {bs : ByteArray} {f : File}
    (h : decodeOriginalAssociatedFile bs = some f) {m : Mark} {t : TypePiece} :
    decodeOriginalRhs f m = some t ↔ SourceOrigin f m ∧
      (f.rows[m.owner]?.bind fun r => authoredRhs r.value m.site) = some t :=
  decode_original_rhs_iff (decoded_original_has_exact_text h).2

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596
