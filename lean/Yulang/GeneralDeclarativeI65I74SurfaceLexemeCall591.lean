import Yulang.GeneralDeclarativeI65I74SurfaceLexemeImpl591

/-! Byte-level witness for the authored method call and operand. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
namespace Provenance591

def CallPrefix (c : Call) : String := "my " ++ c.binding ++ " = "
def CallTail (c : Call) : String := "]." ++ c.method ++ " ()"
def CallText (c : Call) : String := "[" ++ operandText c.item.value ++ CallTail c

def CallBytes (f : File) (s : Span) (c : Call) : Prop :=
  BytesAt f s (CallPrefix c ++ CallText c) ∧ BytesAt f c.site (CallText c) ∧
  BytesAt f c.item.span (operandText c.item.value) ∧
  Span.inside s c.site = true ∧ Span.inside c.site c.item.span = true

theorem original_call_has_exact_source_tokens {f : File} {i : Nat}
    {row : Located Statement} {c : Call} (sc : SyntaxScope f)
    (atRow : f.statements[i]? = some row) (tag : row.value = .invocation c) :
    CallBytes f row.span c := by
  obtain ⟨sp,_,inside⟩ := spelling_of_original_row sc atRow
  unfold SourceSpelling at sp
  rw [tag] at sp inside
  simp only [Bool.and_eq_true_iff] at sp
  have complete : BytesAt f row.span (CallPrefix c ++ CallText c) := by
    apply (bytes_at_iff_text_at ..).mpr
    simpa only [CallPrefix,CallText,CallTail,String.append_assoc] using sp.1.1.2
  have offset : atOffset row.span c.site (CallPrefix c) (CallText c) = true := by
    simpa only [CallPrefix,CallText,CallTail,String.append_assoc] using sp.1.2
  have bp := Bool.and_eq_true_iff.mp inside
  have call : BytesAt f c.site (CallText c) :=
    child_bytes_of_spelling (post := "") (by rwa [String.append_empty]) offset (inside_end_le bp.1)
  have operand : BytesAt f c.item.span (operandText c.item.value) :=
    child_bytes_of_spelling (post := CallTail c) call sp.2 (inside_end_le bp.2)
  exact ⟨complete,call,operand,bp⟩

theorem call_at_has_exact_original_tokens {f : File} {i : Nat} {c : Call}
    (sc : SyntaxScope f) (atCall : CallAt f i c) :
    ∃ row : Located Statement, f.statements[i]? = some row ∧
      row.value = .invocation c ∧ CallBytes f row.span c := by
  unfold CallAt atStmt at atCall
  cases h : f.statements[i]? with
  | none => rw [h] at atCall; contradiction
  | some row =>
    have tag : row.value = .invocation c := by simpa only [h,Option.map_some,Option.some.injEq] using atCall
    exact ⟨row,rfl,tag,original_call_has_exact_source_tokens sc h tag⟩

end Provenance591
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
