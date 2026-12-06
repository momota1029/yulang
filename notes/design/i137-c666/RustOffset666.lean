import Utf8Doc666

namespace Dots.I137.C666.DocJudge

def firstLfPrefix (s : List UInt8) : List UInt8 :=
  s.takeWhile (fun b => b != 10)

def rustByteOffset (s : List UInt8) : Option Nat :=
  let p := firstLfPrefix s
  if p.length = s.length then none
  else some (p.length - if p.getLast? == some 13 then 1 else 0)

theorem raw_conserve (s : List UInt8) : (rawSplit s).1 ++ (rawSplit s).2 = s := by
  induction s with
  | nil => rfl
  | cons b bs ih =>
    cases h : byteNewlineHead (b::bs) <;> simp [rawSplit,h,ih]

theorem raw_prefix_no_lf (s : List UInt8) : 10 ∉ (rawSplit s).1 := by
  induction s with
  | nil => simp [rawSplit]
  | cons b bs ih =>
    by_cases h : byteNewlineHead (b::bs) = true
    · simp [rawSplit,h]
    · have no : (10 : UInt8) ≠ b := by
        intro e
        rw [← e] at h
        exact h rfl
      simp [rawSplit,h,no,ih]

theorem raw_tail_shape (s : List UInt8) :
    (rawSplit s).2 = [] ∨
      (∃ tail, (rawSplit s).2 = 10::tail) ∨
      (∃ tail, (rawSplit s).2 = 13::10::tail) := by
  induction s with
  | nil => exact Or.inl rfl
  | cons b bs ih =>
    by_cases h : byteNewlineHead (b::bs) = true
    · rw [rawSplit,ite_eq_left h]
      right
      unfold byteNewlineHead at h
      split at h
      · exact Or.inr ⟨_,by assumption⟩
      · exact Or.inl ⟨_,by assumption⟩
      · contradiction
    · simpa [rawSplit,h] using ih

theorem single_lf_has_no_stray_cr (s : List UInt8) (tail : List UInt8)
    (endIsLf : (rawSplit s).2 = 10::tail) :
    (rawSplit s).1.getLast? ≠ some 13 := by
  induction s with
  | nil => simp [rawSplit] at endIsLf
  | cons b bs ih =>
    by_cases h : byteNewlineHead (b::bs) = true
    · simp [rawSplit,h]
    · have end' : (rawSplit bs).2 = 10::tail := by simpa [rawSplit,h] using endIsLf
      cases pr : (rawSplit bs).1 with
      | nil =>
        have eq : bs = 10::tail := by
          have t := raw_conserve bs
          simpa [pr,end'] using t.symm
        have ne : b ≠ 13 := by
          intro e
          subst b
          subst bs
          exact h rfl
        simp [rawSplit,h,pr,ne]
      | cons c cs =>
        have notCr := ih end'
        simpa [rawSplit,h,pr] using notCr

private theorem firstLfPrefix_append (plain more : List UInt8) (noLF : 10 ∉ plain) :
    firstLfPrefix (plain++more) = plain++firstLfPrefix more := by
  induction plain with
  | nil => simp
  | cons a as ih =>
    have n : a ≠ 10 := by
      intro e
      exact noLF (e ▸ List.mem_cons_self)
    have na : 10 ∉ as := fun h => noLF (.tail _ h)
    simp [firstLfPrefix,n] at ih ⊢
    rw [ih na]

theorem rust_offset_matches_split (s : List UInt8) :
    rustByteOffset s = if (rawSplit s).2.isEmpty then none else some (rawSplit s).1.length := by
  let p := (rawSplit s).1
  let r := (rawSplit s).2
  have shape : r = [] ∨ (∃ t, r=10::t) ∨ (∃ t, r=13::10::t) := raw_tail_shape s
  have joined : p++r=s := raw_conserve s
  have span := firstLfPrefix_append p r (raw_prefix_no_lf s)
  change rustByteOffset s = if r.isEmpty then none else some p.length
  rcases shape with emp|⟨t,lf⟩|⟨t,crlf⟩
  · have eq : firstLfPrefix s = p := by
      rw [joined] at span
      simpa [emp,firstLfPrefix] using span
    have len : p.length = s.length := by simpa [emp] using congrArg List.length joined
    simp [rustByteOffset,eq,len,emp]
  · have eq : firstLfPrefix s = p := by
      rw [joined,lf] at span
      simpa [firstLfPrefix] using span
    have ne : p.length ≠ s.length := by
      have len := congrArg List.length joined
      simp only [lf,List.length_append,List.length_cons] at len
      omega
    have lastNo : p.getLast? ≠ some 13 := single_lf_has_no_stray_cr s t lf
    simp [rustByteOffset,eq,ne,lf,lastNo]
  · have eq : firstLfPrefix s = p++[13] := by
      rw [joined,crlf] at span
      simpa [firstLfPrefix] using span
    have ne : (p++([13] : List UInt8)).length ≠ s.length := by
      have len := congrArg List.length joined
      simp only [crlf,List.length_append,List.length_cons,List.length_nil] at len ⊢
      omega
    rw [rustByteOffset,eq,ite_eq_right ne]
    simp [crlf,List.length_append]

theorem rust_offset_matches_document (s : List Char) :
    rustByteOffset (encode s) =
      if (splitPhysical s).2.isEmpty then none else some (encode (splitPhysical s).1).length := by
  rw [rust_offset_matches_split,document_scan_matches_bytes]
  cases h : (splitPhysical s).2 with
  | nil => rfl
  | cons c cs =>
    cases e : String.utf8EncodeChar c with
    | nil =>
      have k := congrArg List.length e
      have pos := Char.utf8Size_pos c
      simp at k
      omega
    | cons b bs => simp [encode,e]

theorem encode_toByteArray (s : List Char) :
    (encode s).toByteArray = (String.ofList s).toUTF8 := by
  rw [String.toUTF8_eq_toByteArray,String.toByteArray_ofList]
  rfl

theorem string_native_offset (s : String) :
    rustByteOffset s.toUTF8.data.toList =
      if (splitPhysical s.toList).2.isEmpty then none
      else some (String.ofList (splitPhysical s.toList).1).utf8ByteSize := by
  have enc := encode_toByteArray s.toList
  rw [String.ofList_toList] at enc
  have b : (encode s.toList) = s.toUTF8.data.toList := by
    have h := congrArg (fun z : ByteArray => z.data.toList) enc
    simpa [List.data_toByteArray] using h
  have w : (encode (splitPhysical s.toList).1).length =
      (String.ofList (splitPhysical s.toList).1).utf8ByteSize := by
    have h := congrArg ByteArray.size (encode_toByteArray (splitPhysical s.toList).1)
    change (encode (splitPhysical s.toList).1).toByteArray.size =
      (String.ofList (splitPhysical s.toList).1).toByteArray.size at h
    rw [List.size_toByteArray,String.size_toByteArray] at h
    exact h
  rw [← b,rust_offset_matches_document,w]

theorem rust_offset_or_full_width (s : List Char) :
    (rustByteOffset (String.ofList s).toUTF8.data.toList).getD
      (String.ofList s).utf8ByteSize = (String.ofList (splitPhysical s).1).utf8ByteSize := by
  rw [string_native_offset]
  simp only [String.toList_ofList]
  cases h : (splitPhysical s).2 with
  | nil =>
    have same : (splitPhysical s).1 = s := by
      simpa [h] using physical_parts_conserve s
    simp [same]
  | cons c cs => simp

theorem doc_right_endpoint_uses_raw_offset (s : List Char) (origin : Nat) (m : Marker)
    (h : full s origin (.lineStart 0) = some m) (line : m.kind = .line) :
    let text := String.ofList (s.drop 2)
    let width := (rustByteOffset text.toUTF8.data.toList).getD text.utf8ByteSize
    (lineExtent s origin).map LineExtent.bodyHi = some (origin+2+width) := by
  intro text width
  rw [confirmed_line_extent s origin m h line]
  simp [width,text,rust_offset_or_full_width,utf8Width]

#print axioms raw_conserve
#print axioms raw_prefix_no_lf
#print axioms raw_tail_shape
#print axioms single_lf_has_no_stray_cr
#print axioms rust_offset_matches_split
#print axioms rust_offset_matches_document
#print axioms encode_toByteArray
#print axioms string_native_offset
#print axioms rust_offset_or_full_width
#print axioms doc_right_endpoint_uses_raw_offset

end Dots.I137.C666.DocJudge
