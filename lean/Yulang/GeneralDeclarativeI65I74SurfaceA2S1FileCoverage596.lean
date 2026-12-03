import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FileRanges596

/-! Byte coverage of the uniquely recovered owner list. No ownership is
inferred by searching for a duplicate spelling. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596

open SurfaceA2Goal594
open SurfaceA1Goal570 (Located)

theorem decoded_every_owner_lies_in_original_bytes {bs : ByteArray} {f : File}
    (dec : decodeOriginalAssociatedFile bs = some f) {i : Nat} {r : Located Stmt}
    (loc : f.rows[i]? = some r) :
    r.span.startByte ≤ r.span.endByte ∧ r.span.endByte ≤ bs.size := by
  obtain ⟨bytes,sc⟩ := decoded_original_has_exact_text dec
  obtain ⟨left,right,form,st,en⟩ := scope_factors_original_row sc loc
  rw [bytes,form]
  simp only [String.size_toByteArray,String.utf8ByteSize_append]
  omega

theorem decoded_first_owner_begins_at_byte_zero {bs : ByteArray} {f : File}
    (dec : decodeOriginalAssociatedFile bs = some f) {r : Located Stmt}
    (loc : f.rows[0]? = some r) : r.span.startByte = 0 := by
  have sc := (decoded_original_has_exact_text dec).2
  unfold SyntaxScope scopeCheck rowsRead at sc
  simp only [Bool.and_eq_true_iff] at sc
  cases rows : f.rows with
  | nil => simp [rows] at loc
  | cons a as =>
    have eq : a = r := by simpa [rows] using loc
    subst a
    have pos := sc.1.2
    rw [rows] at pos
    simp only [readPositions,Bool.and_eq_true_iff,beq_iff_eq] at pos
    exact pos.1.1

theorem terminal_owner_before_one_lf {rs : List (Located Stmt)} {n : Nat} {r : Located Stmt}
    (pos : readPositions n rs = true) (terminal : rs.getLast? = some r) :
    n + (document (rs.map Located.value)).utf8ByteSize = r.span.endByte + 1 := by
  induction rs generalizing n with
  | nil => simp at terminal
  | cons a as ih =>
    simp only [readPositions,Bool.and_eq_true_iff,beq_iff_eq] at pos
    obtain ⟨⟨_,endA⟩,tail⟩ := pos
    cases as with
    | nil =>
      have eq : a = r := by simpa using terminal
      subst a
      rw [List.map_cons,document_first]
      change n + (r.value.spell ++ "\n").utf8ByteSize = r.span.endByte + 1
      have one : "\n".utf8ByteSize = 1 := rfl
      rw [String.utf8ByteSize_append,one,endA]
      omega
    | cons b bs =>
      have last : (b::bs).getLast? = some r := by simpa using terminal
      have result := ih tail last
      simp only [List.map_cons] at result
      have two : "\n\n".utf8ByteSize = 2 := rfl
      rw [List.map_cons,document_first]
      simp only [List.map_cons,List.cons_ne_nil,ite_false,String.utf8ByteSize_append,two]
      omega

theorem decoded_last_owner_leaves_exactly_one_byte {bs : ByteArray} {f : File}
    (dec : decodeOriginalAssociatedFile bs = some f) {r : Located Stmt}
    (loc : f.rows.getLast? = some r) : r.span.endByte + 1 = bs.size := by
  obtain ⟨same,sc⟩ := decoded_original_has_exact_text dec
  unfold SyntaxScope scopeCheck rowsRead at sc
  simp only [Bool.and_eq_true_iff,beq_iff_eq] at sc
  have hit := terminal_owner_before_one_lf sc.1.2 loc
  simpa only [same,String.size_toByteArray,sc.1.1,Nat.zero_add] using hit.symm

theorem decoded_last_owner_leaves_original_lf {bs : ByteArray} {f : File}
    (dec : decodeOriginalAssociatedFile bs = some f) {r : Located Stmt}
    (loc : f.rows.getLast? = some r) :
    bs.extract r.span.endByte bs.size = "\n".toByteArray := by
  obtain ⟨same,sc⟩ := decoded_original_has_exact_text dec
  have last := decoded_last_owner_leaves_exactly_one_byte dec loc
  unfold SyntaxScope scopeCheck rowsRead at sc
  simp only [Bool.and_eq_true_iff,beq_iff_eq] at sc
  let body := String.intercalate "\n\n" ((f.rows.map Located.value).map Stmt.spell)
  have form : bs = (body ++ "\n").toByteArray := by rw [same,sc.1.1]; rfl
  have one : "\n".utf8ByteSize = 1 := rfl
  have endEq : r.span.endByte = body.utf8ByteSize := by
    rw [form,String.size_toByteArray,String.utf8ByteSize_append,one] at last
    exact Nat.add_right_cancel last
  rw [form,endEq,String.size_toByteArray,String.utf8ByteSize_append]
  have extract := extract_token body "\n" ""
  simpa using extract

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596
