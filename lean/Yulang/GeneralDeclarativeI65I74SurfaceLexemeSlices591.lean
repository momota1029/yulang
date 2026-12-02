import Yulang.GeneralDeclarativeI65I74SurfaceA1Goal570

/-! UTF-8 evidence for literal tokens in the original scoped surface grammar.
The proof extracts a child slice from the text of the whole source statement;
the stored child coordinates alone are not evidence of the child spelling. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
namespace Provenance591

def BytesAt (f : File) (s : Span) (token : String) : Prop :=
  f.text.toByteArray.extract s.startByte s.endByte = token.toByteArray
instance (f : File) (s : Span) (token : String) : Decidable (BytesAt f s token) :=
  inferInstanceAs (Decidable (_ = _))

theorem bytes_at_iff_text_at (f : File) (s : Span) (token : String) :
    BytesAt f s token ↔ TextAt f s token = true := by
  unfold BytesAt TextAt
  rw [beq_iff_eq]
  exact ByteArray.ext_iff

/-- An exact whole statement plus checked UTF-8 byte offsets gives
the exact child token, including any multibyte characters. -/
theorem child_bytes_of_spelling {f : File} {outer inner : Span}
    {pre tok post : String}
    (whole : BytesAt f outer ((pre ++ tok) ++ post))
    (offset : atOffset outer inner pre tok = true)
    (bound : inner.endByte ≤ outer.endByte) :
    BytesAt f inner tok := by
  simp only [atOffset, Bool.and_eq_true_iff, beq_iff_eq] at offset
  have h := congrArg (fun b : ByteArray =>
      b.extract pre.utf8ByteSize (pre.utf8ByteSize + tok.utf8ByteSize)) whole
  have finish : outer.startByte + (pre.utf8ByteSize + tok.utf8ByteSize) = inner.endByte := by omega
  rw [ByteArray.extract_extract, ← offset.1, finish, Nat.min_eq_left bound] at h
  rw [String.toByteArray_append, ← String.utf8ByteSize_append,
    ← (String.size_toByteArray (s := pre ++ tok)), ByteArray.extract_append_size_left,
    String.toByteArray_append] at h
  exact h.trans (ByteArray.extract_append_eq_right String.size_toByteArray
    (by simp only [ByteArray.size_append, String.size_toByteArray]))

theorem spelling_of_original_row {f : File} {i : Nat} {row : Located Statement}
    (scope : SyntaxScope f) (loc : f.statements[i]? = some row) :
    SourceSpelling f row = true ∧
    Span.inside ⟨0,f.text.utf8ByteSize⟩ row.span = true ∧
    (match row.value with
      | .role _ _ _ _ member => Span.inside row.span member
      | .implementation d =>
          Span.inside row.span d.rhs.span &&
            match d.prereq with
            | none => true
            | some req => Span.inside row.span req.span &&
                decide (req.span.endByte ≤ d.rhs.span.startByte)
      | .recursive r => Span.inside row.span r.rhs
      | .invocation c => Span.inside row.span c.site && Span.inside c.site c.item.span
      | .enum .. => true) = true := by
  have m : row ∈ f.statements := List.mem_of_getElem? loc
  unfold SyntaxScope at scope
  simp only [Bool.and_eq_true_iff] at scope
  have text := scope.1.1.1.1.2
  have spans := scope.1.1.1.1.1
  unfold TextScope at text
  simp only [Bool.and_eq_true_iff] at text
  refine ⟨List.all_eq_true.mp text.1.1.1 _ m,?_⟩
  unfold SpanScope at spans
  exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp spans _ m)

end Provenance591
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
