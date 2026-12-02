import Yulang.GeneralDeclarativeI65I74SurfaceS2Goal575

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.Source576

/-- Generic independent byte algebra, not a statement about the S2 lowerer. -/
theorem covered_window_reads_the_middle_token
    {source before token after : ByteArray} {lo hi : Nat}
    (start : lo ≤ hi) (bound : hi ≤ source.size)
    (whole : source.extract lo hi = before ++ token ++ after) :
    source.extract (lo + before.size) (lo + before.size + token.size) = token := by
  have bytes := congrArg ByteArray.size whole
  rw [ByteArray.size_extract,Nat.min_eq_left bound,ByteArray.size_append,ByteArray.size_append] at bytes
  have fit : lo + (before.size + token.size) ≤ hi := by omega
  calc
    source.extract (lo+before.size) (lo+before.size+token.size) =
        (source.extract lo hi).extract before.size (before.size+token.size) := by
      rw [ByteArray.extract_extract,Nat.min_eq_left fit,Nat.add_assoc]
    _ = ((before ++ token) ++ after).extract before.size (before.size+token.size) := by rw [whole]
    _ = (before ++ token).extract before.size (before.size+token.size) := by
      simpa only [ByteArray.size_append] using
        (ByteArray.extract_append_size_left (a:=before++token) (b:=after) (i:=before.size))
    _ = token := ByteArray.extract_append_eq_right rfl rfl

/-- The decoding of exact bytes also supports a trailing token. -/
theorem covered_window_reads_its_last_token
    {source before token : ByteArray} {lo hi : Nat}
    (start : lo ≤ hi) (bound : hi ≤ source.size)
    (whole : source.extract lo hi = before ++ token) :
    source.extract (hi-token.size) hi = token := by
  have bytes := congrArg ByteArray.size whole
  rw [ByteArray.size_extract,Nat.min_eq_left bound,ByteArray.size_append] at bytes
  have a : hi-token.size = lo+before.size := by omega
  have b : hi = lo+before.size+token.size := by omega
  rw [a,b]
  exact covered_window_reads_the_middle_token start bound (by simpa using whole : 
    source.extract lo hi = before ++ token ++ ByteArray.empty)

/-- Form used by a Boolean check of exact source spelling. Offsets
are bytes even when the prefix contains multi-byte characters. -/
theorem written_utf8_window_reads_the_middle_token
    (source before token after : String) (lo hi : Nat)
    (start : lo ≤ hi) (bound : hi ≤ source.utf8ByteSize)
    (whole : ((source.toUTF8.extract lo hi).data ==
      (before ++ token ++ after).toUTF8.data) = true) :
    (source.toUTF8.extract (lo+before.utf8ByteSize)
      (lo+before.utf8ByteSize+token.utf8ByteSize)).data.toList =
      token.toUTF8.data.toList := by
  have bytes : source.toByteArray.extract lo hi =
      before.toByteArray ++ token.toByteArray ++ after.toByteArray := by
    apply ByteArray.ext_iff.mpr
    simpa only [String.toUTF8_eq_toByteArray,String.toByteArray_append,beq_iff_eq] using whole
  have bb : hi ≤ source.toByteArray.size := by simpa only [String.size_toByteArray] using bound
  have exactToken := covered_window_reads_the_middle_token start bb bytes
  simpa only [String.toUTF8_eq_toByteArray,String.size_toByteArray] using
    congrArg (fun b : ByteArray => b.data.toList) exactToken



/-- Rebuild the ordinary located file from the tape's own byte and row readers. -/
def fileFromTape (t : Tape) : Option File := do
  let bytes ← String.fromUTF8? t.rebuildBytes.toByteArray
  let statements ← t.rebuildStatements
  pure ⟨bytes,statements⟩

private theorem utf8_from_exact_list (s : String) :
    String.fromUTF8? s.toUTF8.data.toList.toByteArray = some s := by
  have a : s.toUTF8.data.toList.toByteArray = s.toByteArray := by
    apply ByteArray.ext_iff.mpr
    simp only [List.data_toByteArray,String.toUTF8_eq_toByteArray,Array.toArray_toList]
  rw [a,String.fromUTF8?,dite_eq_left s.isValidUTF8]
  congr 1

theorem fileFromTape_exact {f : File} {q : Nat} {c : Call} {t : Tape}
    (h : ExactTape f q c t) : fileFromTape t = some f := by
  unfold fileFromTape
  rw [h.wholeBytes,utf8_from_exact_list,h.wholeSyntax]
  cases f
  rfl

theorem located_row_scope {f : File} {i : Nat} {s : Located Statement}
    (h : SyntaxScope f) (hget : f.statements[i]? = some s) :
    (Span.inside ⟨0,f.text.utf8ByteSize⟩ s.span = true ∧
      (match s.value with
        | .role _ _ _ _ member => Span.inside s.span member
        | .implementation d =>
            Span.inside s.span d.rhs.span &&
              match d.prereq with
              | none => true
              | some req => Span.inside s.span req.span &&
                  decide (req.span.endByte ≤ d.rhs.span.startByte)
        | .recursive r => Span.inside s.span r.rhs
        | .invocation c => Span.inside s.span c.site && Span.inside c.site c.item.span
        | .enum .. => true) = true) ∧ SourceSpelling f s = true := by
  have ⟨hspans,htext⟩ := Emit574.syntax_scope_has_text_and_spans h
  have hm := List.mem_of_getElem? hget
  refine ⟨Bool.and_eq_true_iff.mp (List.all_eq_true.mp hspans s hm),?_⟩
  simp only [TextScope,Bool.and_eq_true_iff] at htext
  exact List.all_eq_true.mp htext.1.1.1 s hm

private theorem spelling_reads_final_token {f : File} {outer inner : Span}
    (prologue before token : String)
    (ha : Span.inside ⟨0,f.text.utf8ByteSize⟩ outer = true)
    (hb : TextAt f outer (prologue ++ (before ++ token)) = true)
    (he : atOffset outer inner prologue (before ++ token) = true)
    (ht : 0 < token.utf8ByteSize) :
    Span.inside inner (suffixSpan inner token.utf8ByteSize) = true ∧
    sourceSlice f (suffixSpan inner token.utf8ByteSize) = token.toUTF8.data.toList := by
  have bounds := of_decide_eq_true ha
  simp only [atOffset,Bool.and_eq_true_iff,beq_iff_eq] at he
  have width : (before ++ token).utf8ByteSize = before.utf8ByteSize + token.utf8ByteSize := by
    simp only [String.utf8ByteSize_append]
  rw [width] at he
  have both : (prologue ++ before).utf8ByteSize = prologue.utf8ByteSize + before.utf8ByteSize :=
    String.utf8ByteSize_append
  have hlo : inner.endByte - token.utf8ByteSize =
      outer.startByte + (prologue ++ before).utf8ByteSize := by omega
  have hhi : inner.endByte = outer.startByte + (prologue ++ before).utf8ByteSize +
      token.utf8ByteSize := by omega
  constructor
  · apply decide_eq_true
    change inner.startByte ≤ inner.endByte - token.utf8ByteSize ∧
      inner.endByte - token.utf8ByteSize < inner.endByte ∧ inner.endByte ≤ inner.endByte
    omega
  · have whole : TextAt f outer ((prologue ++ before) ++ token ++ "") = true := by
      simpa only [String.append_empty,String.append_assoc] using hb
    change (f.text.toUTF8.extract (inner.endByte - token.utf8ByteSize) inner.endByte).data.toList = _
    rw [hlo,hhi]
    exact written_utf8_window_reads_the_middle_token f.text (prologue ++ before) token ""
      outer.startByte outer.endByte (Nat.le_of_lt bounds.2.1) bounds.2.2 whole

theorem actual_call_unit_written {f : File} {q : Nat} {c : Call}
    (h : SyntaxScope f) (hc : CallAt f q c) : UnitWritten f c (suffixSpan c.site 2) := by
  unfold CallAt atStmt at hc
  cases he : f.statements[q]? with
  | none => simp [he] at hc
  | some s =>
    have hrow : s.value = .invocation c := by
      simpa only [he,Option.map_some,Option.some.injEq] using hc
    obtain ⟨⟨ha,_⟩,hsp⟩ := located_row_scope h he
    let pre := "my " ++ c.binding ++ " = "
    let before := "[" ++ operandText c.item.value ++ "]." ++ c.method ++ " "
    have same : "[" ++ operandText c.item.value ++ "]." ++ c.method ++ " ()" = before ++ "()" := by
      simp only [before,String.append_assoc]
      congr 1
    rw [SourceSpelling,hrow] at hsp
    dsimp only at hsp
    rw [same] at hsp
    simp only [Bool.and_eq_true_iff] at hsp
    have hf := spelling_reads_final_token pre before "()" ha hsp.1.1.2 hsp.1.2 (by decide)
    have h2 : "()".utf8ByteSize = 2 := by decide
    rw [h2] at hf
    exact ⟨rfl,hf.1,hf.2⟩

theorem actual_recursive_int_written {f : File} {i : Nat} {s : Located Statement} {r : RecBinder}
    (h : SyntaxScope f) (hg : f.statements[i]? = some s) (hr : s.value = .recursive r) :
    Span.inside s.span (intAnnotationSpan s r) = true ∧
      sourceSlice f (intAnnotationSpan s r) = "int".toUTF8.data.toList := by
  obtain ⟨⟨ha,_⟩,hsp⟩ := located_row_scope h hg
  let pre := "my " ++ r.name ++ "(" ++ r.param ++ ": "
  let post := ") = " ++ ("{" ++ r.field ++ ": " ++ r.callee ++ " " ++ r.argument ++ "}")
  have whole : TextAt f s.span (pre ++ "int" ++ post) = true := by
    rw [SourceSpelling,hr] at hsp
    dsimp only at hsp
    simp only [Bool.and_eq_true_iff] at hsp
    have same : ": " ++ "int" ++ ") = " = ": int) = " := by decide
    simpa only [pre,post,←String.append_assoc,←same] using hsp.1.2
  have ht : "int".utf8ByteSize = 3 := by decide
  have bounds := of_decide_eq_true ha
  have b : s.span.endByte ≤ f.text.utf8ByteSize := bounds.2.2
  have held : f.text.toUTF8.extract s.span.startByte s.span.endByte = (pre ++ "int" ++ post).toUTF8 :=
    ByteArray.ext_iff.mpr (eq_of_beq whole)
  have len := congrArg ByteArray.size held
  simp only [ByteArray.size_extract,String.toUTF8_eq_toByteArray,String.size_toByteArray,
    Nat.min_eq_left b,String.utf8ByteSize_append,ht] at len
  constructor
  · apply decide_eq_true
    change s.span.startByte ≤ s.span.startByte + pre.utf8ByteSize ∧
      s.span.startByte + pre.utf8ByteSize < s.span.startByte + pre.utf8ByteSize + 3 ∧
      s.span.startByte + pre.utf8ByteSize + 3 ≤ s.span.endByte
    omega
  · change (f.text.toUTF8.extract (s.span.startByte + pre.utf8ByteSize)
      (s.span.startByte + pre.utf8ByteSize + 3)).data.toList = _
    rw [←ht]
    exact written_utf8_window_reads_the_middle_token f.text pre "int" post
      s.span.startByte s.span.endByte (Nat.le_of_lt bounds.2.1) b whole

theorem actual_role_result_written {f : File} {c : Call} {s : Located Statement}
    {i : Nat} {n b recv : String} {sig : Span} (h : SyntaxScope f)
    (hg : f.statements[i]? = some s) (hr : s.value = .role n b recv c.method sig) :
    ResultSignatureAt f c i n := by
  obtain ⟨⟨ha,_⟩,hsp⟩ := located_row_scope h hg
  let pre := "role " ++ n ++ " '" ++ b ++ ":\n    "
  let before := "our " ++ recv ++ "." ++ c.method ++ ": () -> "
  have same : "our " ++ recv ++ "." ++ c.method ++ ": () -> str" = before ++ "str" := by
    simp only [before,String.append_assoc]
    congr 1
  rw [SourceSpelling,hr] at hsp
  dsimp only at hsp
  rw [same] at hsp
  simp only [Bool.and_eq_true_iff] at hsp
  have hf := spelling_reads_final_token pre before "str" ha hsp.1.2 hsp.2 (by decide)
  have h3 : "str".utf8ByteSize = 3 := by decide
  rw [h3] at hf
  exact ⟨s,b,recv,sig,hg,hr,hf.1,hf.2⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.Source576
