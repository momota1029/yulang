import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FileRoundtrip596

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596

open SurfaceA2Goal594
open SurfaceA1Goal570 (Located)

theorem original_positions_are_monotone {rs : List (Located Stmt)} {n i : Nat}
    {r : Located Stmt} (ordered : readPositions n rs = true) (atRow : rs[i]? = some r) :
    n ≤ r.span.startByte ∧ r.span.startByte ≤ r.span.endByte := by
  induction rs generalizing n i with
  | nil => simp at atRow
  | cons head rs ih =>
    simp only [readPositions,Bool.and_eq_true_iff,beq_iff_eq] at ordered
    obtain ⟨⟨st,en⟩,next⟩ := ordered
    cases i with
    | zero =>
      have h : head = r := by simpa using atRow
      subst r
      omega
    | succ i =>
      have h : rs[i]? = some r := by simpa using atRow
      obtain ⟨a,b⟩ := ih next h
      exact ⟨by omega,b⟩

theorem consecutive_original_ranges {rs : List (Located Stmt)} {n i : Nat}
    {a b : Located Stmt} (ordered : readPositions n rs = true)
    (first : rs[i]? = some a) (second : rs[i+1]? = some b) :
    a.span.endByte + 2 = b.span.startByte := by
  induction rs generalizing n i with
  | nil => simp at first
  | cons head rs ih =>
    simp only [readPositions,Bool.and_eq_true_iff,beq_iff_eq] at ordered
    obtain ⟨⟨_,en⟩,next⟩ := ordered
    cases i with
    | zero =>
      have same : head = a := by simpa using first
      subst a
      have bFirst : rs[0]? = some b := by simpa using second
      cases rs with
      | nil => simp at bFirst
      | cons r tail =>
        have located : r = b := by simpa using bFirst
        subst r
        simp only [readPositions,Bool.and_eq_true_iff,beq_iff_eq] at next
        omega
    | succ i =>
      exact ih next (by simpa using first) (by simpa using second)

theorem increasing_owners_disjoint_original_ranges {rs : List (Located Stmt)} {n i j : Nat}
    {a b : Located Stmt} (ordered : readPositions n rs = true) (before : i < j)
    (first : rs[i]? = some a) (second : rs[j]? = some b) :
    a.span.endByte + 2 ≤ b.span.startByte := by
  induction rs generalizing n i j with
  | nil => simp at first
  | cons head rs ih =>
    simp only [readPositions,Bool.and_eq_true_iff,beq_iff_eq] at ordered
    obtain ⟨⟨_,en⟩,next⟩ := ordered
    cases i with
    | zero =>
      have h : head = a := by simpa using first
      subst a
      cases j with
      | zero => omega
      | succ j =>
        have hit : rs[j]? = some b := by simpa using second
        obtain ⟨start,_⟩ := original_positions_are_monotone next hit
        omega
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        exact ih (i:=i) (j:=j) next (by omega) (by simpa using first) (by simpa using second)

theorem whole_decode_owns_exactly_two_separator_bytes {bs : ByteArray} {f : File}
    (decoded : decodeOriginalAssociatedFile bs = some f) {i : Nat} {a b : Located Stmt}
    (left : f.rows[i]? = some a) (right : f.rows[i+1]? = some b) :
    a.span.endByte + 2 = b.span.startByte := by
  have h := (decoded_original_has_exact_text decoded).2
  unfold SyntaxScope scopeCheck rowsRead at h
  simp only [Bool.and_eq_true_iff] at h
  exact consecutive_original_ranges h.1.2 left right

theorem whole_decode_distinct_source_owners_do_not_overlap {bs : ByteArray} {f : File}
    (decoded : decodeOriginalAssociatedFile bs = some f) {i j : Nat} {a b : Located Stmt}
    (before : i < j) (left : f.rows[i]? = some a) (right : f.rows[j]? = some b) :
    a.span.endByte + 2 ≤ b.span.startByte := by
  have h := (decoded_original_has_exact_text decoded).2
  unfold SyntaxScope scopeCheck rowsRead at h
  simp only [Bool.and_eq_true_iff] at h
  exact increasing_owners_disjoint_original_ranges h.1.2 before left right


theorem separator_is_written_between_adjacent_rows {rs : List (Located Stmt)}
    {i : Nat} {a b : Located Stmt} (pre : String)
    (ordered : readPositions pre.utf8ByteSize rs = true)
    (first : rs[i]? = some a) (second : rs[i+1]? = some b) :
    ∃ l r, pre ++ document (rs.map Located.value) = (l ++ "\n\n") ++ r ∧
      l.utf8ByteSize = a.span.endByte := by
  induction rs generalizing i pre with
  | nil => simp at first
  | cons head rem ih =>
    simp only [readPositions,Bool.and_eq_true_iff,beq_iff_eq] at ordered
    obtain ⟨⟨_,en⟩,next⟩ := ordered
    have nonempty : rem.map Located.value ≠ [] := by
      cases rem
      · cases i <;> simp at second
      · simp
    cases i with
    | zero =>
      have headEq : head = a := by simpa using first
      subst a
      refine ⟨pre ++ head.value.spell,document (rem.map Located.value),?_,?_⟩
      · rw [List.map_cons,document_first]
        simp [nonempty,String.append_assoc]
      · simpa only [String.utf8ByteSize_append] using en.symm
    | succ i =>
      have h1 : rem[i]? = some a := by simpa using first
      have h2 : rem[i+1]? = some b := by simpa using second
      have width : "\n\n".utf8ByteSize = 2 := rfl
      have newWidth : (pre ++ head.value.spell ++ "\n\n").utf8ByteSize =
          pre.utf8ByteSize + head.value.spell.utf8ByteSize + 2 := by
        simp only [String.utf8ByteSize_append,width]
      obtain ⟨l,r,source,start⟩ := ih (pre ++ head.value.spell ++ "\n\n")
        (by rwa [newWidth]) h1 h2
      refine ⟨l,r,?_,start⟩
      rw [List.map_cons,document_first]
      simpa [nonempty,String.append_assoc] using source

theorem whole_decode_reads_exact_original_separator {bs : ByteArray} {f : File}
    (decoded : decodeOriginalAssociatedFile bs = some f) {i : Nat} {a b : Located Stmt}
    (left : f.rows[i]? = some a) (right : f.rows[i+1]? = some b) :
    bs.extract a.span.endByte b.span.startByte = "\n\n".toByteArray := by
  obtain ⟨bytes,sc⟩ := decoded_original_has_exact_text decoded
  have gap := whole_decode_owns_exactly_two_separator_bytes decoded left right
  unfold SyntaxScope scopeCheck rowsRead at sc
  simp only [Bool.and_eq_true_iff,beq_iff_eq] at sc
  obtain ⟨l,r,form,pos⟩ := separator_is_written_between_adjacent_rows ""
    (by simpa using sc.1.2) left right
  simp only [String.empty_append] at form
  have width : "\n\n".utf8ByteSize = 2 := rfl
  rw [bytes,sc.1.1,form,←gap,←pos,←width]
  exact extract_token l "\n\n" r

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596
