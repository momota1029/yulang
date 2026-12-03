import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FileScope596

/-! Whole-file completeness, proved from the actual lexical scanner.
There is no input row span table; the scanner both determines statement
order and advances the byte cursor. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596

open SurfaceA2Goal594
open SurfaceA1Goal570 (Located Span)

theorem document_has_enough_characters (ss : List Stmt) :
    ss.length + 1 ≤ (document ss).toList.length := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    rw [document_first]
    cases ss with
    | nil =>
      have sc : 0 < s.spell.toList.length := by
        cases s <;> simp [Stmt.spell, implLead, String.toList_append]
      simp only [ite_true, String.toList_append,List.length_append,
        List.length_cons,List.length_nil] at *
      change 2 ≤ s.spell.toList.length + 1
      omega
    | cons t ts =>
      simp only [List.cons_ne_nil, ite_false, String.toList_append, List.length_append,
        List.length_cons]
      have nl : "\n\n".toList.length = 2 := rfl
      rw [nl]
      simp only [List.length_cons] at ih
      omega

theorem document_cons_is_not_empty_document (s : Stmt) (ss : List Stmt) :
    (document (s::ss)).toList ≠ ['\n'] := by
  intro h
  have enough := document_has_enough_characters (s::ss)
  rw [h] at enough
  simp at enough

theorem scan_rows_reads_document {ss : List Stmt} (ne : ss ≠ [])
    (all : ∀ s ∈ ss, ReadsRow s) {fuel : Nat} (enough : ss.length ≤ fuel)
    (start : Nat) :
    scanRows fuel start (document ss).toList = some (makeRows start ss,[]) := by
  induction ss generalizing fuel start with
  | nil => contradiction
  | cons s ss ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have head : ReadsRow s := all s (by simp)
      cases ss with
      | nil =>
        have shape : (document [s]).toList = WrittenRow s [] := by
          rw [document_first]
          simp [WrittenRow,String.toList_append]
        rw [shape,scanRows,head []]
        rfl
      | cons t ts =>
        have shape : (document (s::t::ts)).toList =
            WrittenRow s ('\n' :: (document (t::ts)).toList) := by
          rw [document_first]
          simp [WrittenRow,String.toList_append,List.append_assoc]
        rw [shape,scanRows,head]
        have nextFuel : (t::ts).length ≤ fuel := by
          simp only [List.length_cons] at enough ⊢
          omega
        have next := ih (by simp) (fun x m => all x (List.mem_cons_of_mem _ m))
          nextFuel (start+s.spell.utf8ByteSize+2)
        cases chars : (document (t::ts)).toList with
        | nil =>
          have many := document_has_enough_characters (t::ts)
          rw [chars] at many
          simp at many
        | cons a as =>
          rw [chars] at next
          change (do
            let (rows,rest) ← scanRows fuel (start + s.spell.utf8ByteSize + 2) (a::as)
            pure (Located.mk (Span.mk start (start+s.spell.utf8ByteSize)) s :: rows,rest)) = _
          rw [next]
          rfl

theorem scan_candidate_reads_document (ss : List Stmt) (all : ∀ s ∈ ss, ReadsRow s) :
    scanCandidate (document ss) = some (makeRows 0 ss) := by
  cases ss with
  | nil => rfl
  | cons s ss =>
    have notempty := document_cons_is_not_empty_document s ss
    have enough : (s::ss).length ≤ (document (s::ss)).toList.length + 1 := by
      have lower := document_has_enough_characters (s::ss)
      omega
    have hit := scan_rows_reads_document (by simp) all enough 0
    simp [scanCandidate,notempty,hit]

theorem decodeText_roundtrip {f : File} (sc : SyntaxScope f) :
    decodeText f.text = some f := by
  refine (decodeText_iff f.text f).mpr ⟨rfl,?_,sc⟩
  have text : f.text = document (f.rows.map Located.value) := by
    have h := sc
    unfold SyntaxScope scopeCheck rowsRead at h
    simp only [Bool.and_eq_true_iff,beq_iff_eq] at h
    exact h.1.1
  rw [text,scan_candidate_reads_document]
  · exact congrArg some (canonical_row_positions sc).symm
  · intro s sm
    obtain ⟨r,rm,eq⟩ := List.mem_map.mp sm
    obtain ⟨i,atRow⟩ := List.mem_iff_getElem?.mp rm
    rw [←eq]
    exact scope_every_statement_reads sc atRow

theorem authoredAssociatedDecoderComplete {bs : ByteArray} {f : File}
    (ref : AuthoredFile bs f) : decodeOriginalAssociatedFile bs = some f := by
  obtain ⟨rfl,sc,_⟩ := ref
  simp [decodeOriginalAssociatedFile,string_from_its_own_bytes,decodeText_roundtrip sc]

theorem original_file_decoder_iff_actual_written_file (bs : ByteArray) (f : File) :
    decodeOriginalAssociatedFile bs = some f ↔ AuthoredFile bs f :=
  ⟨authoredAssociatedDecoderSound,authoredAssociatedDecoderComplete⟩

theorem original_file_owner_list_unique {bs : ByteArray} {f g : File}
    (first : AuthoredFile bs f) (second : AuthoredFile bs g) : f = g := by
  have a := authoredAssociatedDecoderComplete first
  have b := authoredAssociatedDecoderComplete second
  exact Option.some.inj (a.symm.trans b)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596
