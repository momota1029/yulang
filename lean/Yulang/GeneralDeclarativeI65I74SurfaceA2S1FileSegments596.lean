import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FileCoverage596

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596

open SurfaceA2Goal594
open SurfaceA1Goal570 (Located)

/-- Reassemble original ownership slices with byte-level separators,
without any reserialization of the candidate source file. -/
def restoreFromOriginalSlices : List ByteArray → ByteArray
  | [] => "\n".toByteArray
  | [b] => b ++ "\n".toByteArray
  | a :: b :: rest => a ++ "\n\n".toByteArray ++ restoreFromOriginalSlices (b::rest)

theorem restored_spelling_byte_slices_equal_document (ss : List Stmt) :
    restoreFromOriginalSlices (ss.map fun s => s.spell.toByteArray) =
      (document ss).toByteArray := by
  induction ss with
  | nil => rfl
  | cons s tail ih =>
    rw [document_first]
    cases tail with
    | nil => simp [restoreFromOriginalSlices,String.toByteArray_append]
    | cons t ts =>
      simp only [List.cons_ne_nil,ite_false,List.map_cons] at *
      rw [restoreFromOriginalSlices,ih]
      simp only [String.toByteArray_append,ByteArray.append_assoc]

theorem restore_the_actual_original_from_decoded_byte_slices {bs : ByteArray} {f : File}
    (dec : decodeOriginalAssociatedFile bs = some f) :
    restoreFromOriginalSlices
      (f.rows.map fun r => bs.extract r.span.startByte r.span.endByte) = bs := by
  obtain ⟨same,sc,owned⟩ := authoredAssociatedDecoderSound dec
  have eq : (f.rows.map fun r => bs.extract r.span.startByte r.span.endByte) =
      f.rows.map (fun r => r.value.spell.toByteArray) := by
    apply List.map_congr_left
    intro r mem
    obtain ⟨i,loc⟩ := List.mem_iff_getElem?.mp mem
    exact owned i r loc
  unfold SyntaxScope scopeCheck rowsRead at sc
  simp only [Bool.and_eq_true_iff,beq_iff_eq] at sc
  have joined := restored_spelling_byte_slices_equal_document (f.rows.map Located.value)
  simp only [List.map_map,Function.comp_def] at joined
  rw [eq,joined,←sc.1.1,←same]

theorem original_statement_spelling_nonempty (s : Stmt) : 0 < s.spell.utf8ByteSize := by
  by_cases size : s.spell.utf8ByteSize = 0
  · have blank := String.utf8ByteSize_eq_zero_iff.mp size
    have len : 0 < s.spell.toList.length := by
      cases s <;> simp [Stmt.spell, implLead, String.toList_append]
    rw [blank] at len
    simp at len
  · omega

theorem every_decoded_statement_has_positive_byte_width {bs : ByteArray} {f : File}
    (dec : decodeOriginalAssociatedFile bs = some f) {i : Nat} {r : Located Stmt}
    (loc : f.rows[i]? = some r) : r.span.startByte < r.span.endByte := by
  obtain ⟨_,_,_,_,fin⟩ := scope_factors_original_row (decoded_original_has_exact_text dec).2 loc
  have pos := original_statement_spelling_nonempty r.value
  omega

theorem invalid_utf8_never_yields_authored_file {bs : ByteArray}
    (bad : String.fromUTF8? bs = none) :
    decodeOriginalAssociatedFile bs = none := by
  simp [decodeOriginalAssociatedFile,bad]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596
