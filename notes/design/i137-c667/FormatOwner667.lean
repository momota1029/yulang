import UnicodeBytes667

namespace Dots.I137.C667.Quotes
open Dots.I137.C666.DocJudge

def formatKeep (c : Char) : Bool := c != '{'
def formatKeepByte (b : UInt8) : Bool := b != 123

theorem format_codec (c : Char) :
    (String.utf8EncodeChar c).all (fun b => formatKeepByte b == formatKeep c) = true := by
  by_cases atOpen : c = '{'
  · subst c
    rfl
  · apply List.all_eq_true.mpr
    intro b member
    have ne : b ≠ 123 := by
      intro e
      subst b
      exact atOpen (Char.toNat_inj.mp (small_input_byte_character c 123 (by decide) member))
    simp only [formatKeep,formatKeepByte,bne,beq_eq_false_iff_ne.mpr ne,
      beq_eq_false_iff_ne.mpr atOpen,Bool.not_false]
    rfl

structure FormatCut where
  rawText : List Char
  brace : List Char
  body : List Char
  deriving DecidableEq, Repr

def splitFormat (s : List Char) : FormatCut :=
  let pre := s.takeWhile formatKeep
  let tail := s.dropWhile formatKeep
  match tail with
  | '{'::rest => ⟨pre,['{'],rest⟩
  | _ => ⟨pre,[],tail⟩

theorem tail_brace_or_eof (s : List Char) :
    s.dropWhile formatKeep = [] ∨ ∃ r, s.dropWhile formatKeep = '{'::r := by
  induction s with
  | nil => simp
  | cons c cs ih =>
    by_cases h : c = '{'
    · subst c
      have no : formatKeep '{' = false := rfl
      simp [no]
    · have yes : formatKeep c = true := by simp [formatKeep,h]
      simpa [yes] using ih

theorem take_format_has_no_brace (s : List Char) :
    '{' ∉ s.takeWhile formatKeep := by
  induction s with
  | nil => simp
  | cons c cs ih =>
    by_cases h : c = '{'
    · subst c
      have no : formatKeep '{' = false := rfl
      simp [no]
    · have yes : formatKeep c = true := by simp [formatKeep,h]
      simp [yes,Ne.symm h,ih]

theorem format_partition (s : List Char) :
    (splitFormat s).rawText ++ (splitFormat s).brace ++ (splitFormat s).body = s := by
  have p : s.takeWhile formatKeep ++ s.dropWhile formatKeep = s := List.takeWhile_append_dropWhile
  rcases tail_brace_or_eof s with e|⟨r,e⟩
  · simpa [splitFormat,e] using p
  · simpa [splitFormat,e,List.append_assoc] using p

theorem native_first_unowned_brace (s : String) :
    s.toUTF8.data.toList.takeWhile formatKeepByte = encode (splitFormat s.toList).rawText ∧
    s.toUTF8.data.toList.dropWhile formatKeepByte =
      encode (splitFormat s.toList).brace ++ encode (splitFormat s.toList).body := by
  rw [raw_bytes_are_encoded]
  have part := encode_selected_prefix formatKeep formatKeepByte format_codec s.toList
  rcases tail_brace_or_eof s.toList with e|⟨r,e⟩
  · rw [part.1,part.2,e]
    simp [e,splitFormat,encode]
  · rw [part.1,part.2,e]
    simp [splitFormat,e,encode]

theorem no_brace_no_premature_close (s : List Char) (free : '{' ∉ s) :
    splitFormat s = ⟨s,[],[]⟩ := by
  have eq : s.takeWhile formatKeep = s ∧ s.dropWhile formatKeep = [] := by
    induction s with
    | nil => simp
    | cons c cs ih =>
      have ne : c ≠ '{' := fun h => free (h ▸ List.mem_cons_self)
      have yes : formatKeep c = true := by simp [formatKeep,ne]
      have rest : '{' ∉ cs := fun h => free (.tail _ h)
      simp [yes,(ih rest).1,(ih rest).2]
  simp [splitFormat,eq.1,eq.2]

theorem brace_immediately_hands_body (s : List Char) :
    splitFormat ('{'::s) = ⟨[],['{'],s⟩ := by
  have e : formatKeep '{' = false := rfl
  simp [splitFormat,e]

theorem format_byte_anchor (origin : Nat) (s : String) (attached : (splitFormat s.toList).brace = ['{']) :
    let b := (splitFormat s.toList)
    origin + (s.toUTF8.data.toList.takeWhile formatKeepByte).length + 1 =
      origin + utf8Width (b.rawText ++ b.brace) := by
  intro b
  rw [(native_first_unowned_brace s).1]
  change origin + (encode b.rawText).length + 1 = _
  have eq : encode (b.rawText ++ b.brace) = encode b.rawText ++ ([123] : List UInt8) := by
    have hh : b.brace = ['{'] := attached
    rw [hh]
    simp only [encode,List.flatMap_append]
    rfl
  rw [← encode_width,eq,List.length_append]
  rfl

theorem format_known_raw_prefix (pre s : List Char) (no : '{' ∉ pre) :
    splitFormat (pre++s) =
      ⟨pre++(splitFormat s).rawText,(splitFormat s).brace,(splitFormat s).body⟩ := by
  have spans :
      (pre++s).takeWhile formatKeep = pre++s.takeWhile formatKeep ∧
      (pre++s).dropWhile formatKeep = s.dropWhile formatKeep := by
    induction pre with
    | nil => simp
    | cons c cs ih =>
      have hc : formatKeep c = true := by
        have ne : c ≠ '{' := fun e => no (e ▸ List.mem_cons_self)
        simp [formatKeep,ne]
      have rest : '{' ∉ cs := fun m => no (.tail _ m)
      simp [hc,(ih rest).1,(ih rest).2]
  unfold splitFormat
  rw [spans.1,spans.2]
  rcases tail_brace_or_eof s with e|⟨r,e⟩ <;> simp [e]

theorem format_quote_run_and_crlf_are_raw (n : Nat) (tail : List Char) :
    let chunk := List.replicate n '"' ++ ['
','
']
    splitFormat (chunk++tail) =
      ⟨chunk++(splitFormat tail).rawText,(splitFormat tail).brace,(splitFormat tail).body⟩ := by
  intro chunk
  apply format_known_raw_prefix
  simp [chunk]

#print axioms format_codec
#print axioms tail_brace_or_eof
#print axioms take_format_has_no_brace
#print axioms format_partition
#print axioms native_first_unowned_brace
#print axioms no_brace_no_premature_close
#print axioms brace_immediately_hands_body
#print axioms format_byte_anchor
#print axioms format_known_raw_prefix
#print axioms format_quote_run_and_crlf_are_raw

end Dots.I137.C667.Quotes
