import Yulang.GeneralDeclarativeI65I74SurfaceA2I130Layout645

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

/-- Reading the original token at the concatenation-derived slice does not
rely on an equality of decoded text or ordinal alone. -/
theorem written_slice_from_splice645 {text before token after : String}
    (same : text = before ++ token ++ after) (pos : 0 < token.utf8ByteSize) :
    let s := I122.slice before.utf8ByteSize token
    s.lo < s.hi ∧ s.hi ≤ text.toUTF8.size ∧
      text.toUTF8.extract s.lo s.hi = token.toUTF8 := by
  subst text
  change before.utf8ByteSize < before.utf8ByteSize + token.utf8ByteSize ∧
    before.utf8ByteSize + token.utf8ByteSize ≤ (before ++ token ++ after).toUTF8.size ∧ _
  have room : (before ++ token ++ after).toUTF8.size =
      before.utf8ByteSize + token.utf8ByteSize + after.utf8ByteSize := by
    simp
  exact ⟨by omega,by rw [room]; omega, splice_window before token after⟩

theorem original_token_from_decl645 {d : UpperDoc} {f : Source2}
    (l : d.Lex) (can : CanonicalMulti d.preludeOnlyText.toUTF8 f.consumerRow f)
    {i : Nat} {row : Row2} (atRow : f.rows[i]? = some row)
    (ls : List String) (front token rest : String) (tail : List String)
    (rowText : row.emit = String.intercalate "\n" (ls ++ (front ++ token ++ rest)::tail))
    (pos : 0 < token.utf8ByteSize) (flag : Bool) :
    OriginalTokenBytes645 d.emit.toUTF8 (originalToken645 d f i ls front token flag) := by
  obtain ⟨before,after,out,asz⟩ := original_decl_splice645 l can atRow
  have atLine : (ls ++ (front ++ token ++ rest)::tail)[ls.length]? =
      some (front ++ token ++ rest) := by simp
  obtain ⟨lb,la,inn,isz⟩ := intercalate_row_splice645 "\n" _ _ _ atLine
  have isize : lb.utf8ByteSize = I122.linesBytes ls := by
    rw [isz,List.take_append_of_le_length (Nat.le_refl ls.length)]
    simp [I122.linesBytes,show "\n".utf8ByteSize = 1 by decide]
  have whole : d.emit = (before ++ lb ++ front) ++ token ++ (rest ++ la ++ after) := by
    rw [out,rowText,inn]
    simp only [String.append_assoc]
  have hh := written_slice_from_splice645 whole pos
  have sz : (before ++ lb ++ front).utf8ByteSize =
      originalRow645 d f i + I122.linesBytes ls + front.utf8ByteSize := by
    simp [String.utf8ByteSize_append,asz,isize]
  dsimp only at hh
  rw [sz] at hh
  exact hh

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643
