import Yulang.GeneralDeclarativeI65I74SurfaceA2I118Fit620

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
open SurfaceA1Goal570 (Span Located quoted)

theorem factor_canonical_original_row {xs : List (Located Row)} {a : Located Row}
    (pre : String) (layoutOK : layout pre.utf8ByteSize xs = true) (ha : a ∈ xs) :
    ∃ l r : String, pre ++ renderRows xs = (l ++ a.value.spell) ++ r ∧
      l.utf8ByteSize = a.span.startByte ∧
      a.span.endByte = a.span.startByte + a.value.spell.utf8ByteSize := by
  induction xs generalizing pre with
  | nil => simp at ha
  | cons row xs ih =>
    obtain ⟨own,rest⟩ := by simpa only [layout,Bool.and_eq_true,beq_iff_eq] using layoutOK
    have st : row.span.startByte = pre.utf8ByteSize := congrArg Span.startByte own
    have en : row.span.endByte = pre.utf8ByteSize + row.value.spell.utf8ByteSize := congrArg Span.endByte own
    rcases List.mem_cons.mp ha with rfl | tail
    · exact ⟨pre,(if xs = [] then "\n" else "\n\n" ++ renderRows xs),
        by simp [render_cons,String.append_assoc],st.symm,by rw [st,en]⟩
    · have hn : xs ≠ [] := by rintro rfl; simp at tail
      have prev : (pre ++ row.value.spell ++ "\n\n").utf8ByteSize =
          pre.utf8ByteSize + row.value.spell.utf8ByteSize + 2 := by
        have sz : "\n\n".utf8ByteSize = 2 := rfl
        simp only [String.utf8ByteSize_append,sz]
      obtain ⟨l,r,form,start,ending⟩ := ih (pre ++ row.value.spell ++ "\n\n")
        (by rwa [prev]) tail
      exact ⟨l,r,by simpa [render_cons,hn,String.append_assoc] using form,start,ending⟩

theorem slice_at_an_original_row_component {b : ByteArray} {f : File2} {owner : Nat}
    {a : Located Row} (hc : Canonical b f) (ha : f.rows[owner]? = some a)
    {before token after : String} (parts : a.value.spell = (before ++ token) ++ after) :
    let site := spanAt a.span before token
    b.extract site.startByte site.endByte = token.toByteArray := by
  obtain ⟨l,r,form,st,_⟩ := factor_canonical_original_row "" (by simpa using hc.2.1)
    (List.mem_of_getElem? ha)
  have whole : f.render = ((l ++ before) ++ token) ++ (after ++ r) := by
    simpa [renderRows,parts,String.append_assoc] using form
  simp only [spanAt]
  rw [hc.1,whole,←st,←String.utf8ByteSize_append]
  exact S1.extract_token (l ++ before) token (after ++ r)

theorem original_two_where_spans_really_slice_distinct_tokens
    {b : ByteArray} {f : File2} {owner : Nat} {a : Located Row} {d : Impl} {l r : Where}
    (hc : Canonical b f) (rd : WrittenImplAt f owner a d)
    (hl : d.whereClause = some l) (hr : a.value.second = some r) :
    let L := spanAt a.span (implLead d) (whereText l)
    let R := spanAt a.span (implLead d ++ WhereBefore l) (whereText r)
    L.endByte < R.startByte ∧
    b.extract L.startByte L.endByte = (whereText l).toByteArray ∧
    b.extract R.startByte R.endByte = (whereText r).toByteArray := by
  have form : a.value.spell = implLead d ++ (whereText l ++ "\n    ") ++ (whereText r ++ "\n    ") ++
      implOutPrefix d ++ bodyLead d ++ quoted d.body := by
    simp [Row.spell,rd.2,implWherePrefix,hl,hr]
  have gap : "\n    ".utf8ByteSize = 5 := rfl
  refine ⟨?_,?_,?_⟩
  · simp [spanAt,WhereBefore,String.utf8ByteSize_append,gap] <;> omega
  · apply slice_at_an_original_row_component hc rd.1
      (after := "\n    " ++ (whereText r ++ "\n    ") ++ implOutPrefix d ++ bodyLead d ++ quoted d.body)
    simp [form,String.append_assoc]
  · apply slice_at_an_original_row_component hc rd.1
      (after := "\n    " ++ implOutPrefix d ++ bodyLead d ++ quoted d.body)
    simp [form,WhereBefore,String.append_assoc]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
