import Yulang.GeneralDeclarativeI65I74SurfaceLexemeRec591

/-! A nominal operand refers to an enum with the same written name and
written tag. The source index alone is not the relation. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
namespace Provenance591

def EnumText (name tag : String) : String := "enum " ++ name ++ " = " ++ tag

theorem enum_item_has_original_enum_spelling {f : File} {o : Operand} {i : Nat}
    (sc : SyntaxScope f) (item : SourceItem f o (.inl i)) :
    ∃ name tag row, o = .variant name tag ∧ f.statements[i]? = some row ∧
      row.value = .enum name tag ∧ BytesAt f row.span (EnumText name tag) := by
  unfold SourceItem sourceItems at item
  obtain ⟨⟨row,j⟩,mem,pick⟩ := List.mem_filterMap.mp item
  have loc := List.mem_zipIdx_iff_getElem?.mp mem
  cases written : row.value <;> cases op : o <;> simp only [written,op] at pick <;> try contradiction
  case enum.variant rowName rowTag name tag =>
    split at pick
    next same =>
      have src : j = i := Sum.inl.inj (Option.some.inj pick)
      subst j
      obtain ⟨rfl,rfl⟩ := same
      have sp := (spelling_of_original_row sc loc).1
      unfold SourceSpelling at sp
      rw [written] at sp
      simp only [Bool.and_eq_true_iff] at sp
      exact ⟨rowName,rowTag,row,rfl,loc,written,(bytes_at_iff_text_at ..).mpr sp.2⟩
    next => contradiction
  case recursive.recCall _ _ _ =>
    split at pick
    · cases Option.some.inj pick
    · contradiction

end Provenance591
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
