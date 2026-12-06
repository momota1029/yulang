import Ownership661

namespace I137Terminal661

private theorem spelled_nonempty {p : SpellingPiece} (h : Spelled p) : p.chars ≠ [] := by
  unfold Spelled at h
  split at h
  · exact h.2
  · exact h.1
  · rw [h]
    simp
  · rw [h]
    simp
  · rw [h]
    simp
  · rw [h]
    simp

theorem raw_nonempty {ps : List SpellingPiece} (ne : ps ≠ [])
    (h : ∀ p ∈ ps, Spelled p) : rawOf ps ≠ "" := by
  intro eq
  cases ps with
  | nil => contradiction
  | cons p rest =>
    have parts := spelled_nonempty (h p List.mem_cons_self)
    have sem := congrArg String.toList eq
    simp only [rawOf,String.toList_ofList,String.toList_empty,List.flatMap_cons,
      List.append_eq_nil_iff] at sem
    exact parts sem.1

end I137Terminal661

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661

open I137Terminal661

def physicalWindow (site : FileSite) (before body : String) : FileSite :=
  ⟨site.path,site.row,site.lo + before.toUTF8.size,
    site.lo + (before.toUTF8.size + body.toUTF8.size)⟩

def receiverWindow (site : FileSite) (p : OwnedTape) : FileSite :=
  physicalWindow site (rawOf p.header) (rawOf p.receiver)
def fieldWindow (site : FileSite) (p : OwnedTape) : FileSite :=
  physicalWindow site (rawOf p.header ++ rawOf p.receiver) (rawOf p.field)
def argumentWindow (site : FileSite) (p : OwnedTape) : FileSite :=
  physicalWindow site (rawOf p.header ++ rawOf p.receiver ++ rawOf p.field ++ rawOf p.separator)
    (rawOf p.argument)

private theorem extract_middle (l m r : ByteArray) :
    (l ++ m ++ r).extract l.size (l.size + m.size) = m := by
  rw [ByteArray.extract_append]
  simp only [ByteArray.size_append,Nat.sub_self]
  rw [show l.size - (l.size + m.size) = 0 by omega,
    ByteArray.extract_same,ByteArray.append_empty]
  exact ByteArray.extract_append_eq_right rfl rfl

theorem middle_has_original_bytes (files : List OriginalFile) (site : FileSite)
    (pre line before part after : String) (sl : SlicesWritten files site pre line)
    (whole : line = before ++ part ++ after) (nonempty : part ≠ "") :
    WindowInOriginal files part.toUTF8 (physicalWindow site before part) := by
  obtain ⟨f,same,⟨pos,ending,_⟩,_,lineDecodes⟩ := sl
  have bounded : site.hi ≤ f.bytes.size := by omega
  have width : line.toUTF8.size = site.hi - site.lo := by
    rw [lineDecodes.2,ByteArray.size_extract,Nat.min_eq_left bounded]
  have lineBytes :
      line.toUTF8 = before.toUTF8 ++ part.toUTF8 ++ after.toUTF8 := by
    rw [whole]
    simp only [String.toUTF8_eq_toByteArray,String.toByteArray_append]
  have full : site.hi = site.lo + before.toUTF8.size + part.toUTF8.size + after.toUTF8.size := by
    rw [lineBytes,ByteArray.size_append,ByteArray.size_append] at width
    omega
  have lens : 0 < part.toUTF8.size := by
    apply Nat.pos_of_ne_zero
    intro z
    apply nonempty
    apply String.isEmpty_iff.mp
    apply String.isEmpty_iff_utf8ByteSize_eq_zero.mpr
    simpa only [String.toUTF8_eq_toByteArray,String.size_toByteArray] using z
  refine ⟨f,same,?_,?_,?_⟩
  · simp only [physicalWindow]
    omega
  · simp only [physicalWindow]
    omega
  · change f.bytes.extract (site.lo + before.toUTF8.size)
        (site.lo + (before.toUTF8.size + part.toUTF8.size)) = part.toUTF8
    have ev := ByteArray.extract_extract (a := f.bytes) (i := site.lo) (j := site.hi)
        (k := before.toUTF8.size) (l := before.toUTF8.size + part.toUTF8.size)
    have fits : site.lo + (before.toUTF8.size + part.toUTF8.size) ≤ site.hi := by omega
    rw [Nat.min_eq_left fits,← lineDecodes.2,lineBytes,extract_middle] at ev
    exact ev.symm

/-- One original terminal binding supplies three enclosing physical source
windows for comparison against the same Rust binding owner. No accepted
checker result can supply a replacement spelling or alternate byte path. -/
theorem one_call_three_windows (files : List OriginalFile) (site : FileSite)
    (h : AtWritten files site) :
    ∃ p : OwnedTape, (∀ t ∈ p.pieces, Spelled t) ∧
      WindowInOriginal files (rawOf p.receiver).toUTF8 (receiverWindow site p) ∧
      WindowInOriginal files (rawOf p.field).toUTF8 (fieldWindow site p) ∧
      WindowInOriginal files (rawOf p.argument).toUTF8 (argumentWindow site p) := by
  obtain ⟨pre,line,sl,_,hw⟩ := h
  obtain ⟨n,m,r,a,p,_,_,_,_,_,rcv,fld,_,arg,all,spelling⟩ :=
      physical_owner_witness line hw
  have recvNe : p.receiver ≠ [] := by
    intro e
    simp [e,recvCore] at rcv
  have fieldNe : p.field ≠ [] := by
    intro e
    simp [e,fieldCore] at fld
  have argNe : p.argument ≠ [] := by
    intro e
    simp [e,argCore] at arg
  have recvBytes := raw_nonempty recvNe (fun t ht => all t (by
    simp [OwnedTape.pieces,ht]))
  have fieldBytes := raw_nonempty fieldNe (fun t ht => all t (by
    simp [OwnedTape.pieces,ht]))
  have argBytes := raw_nonempty argNe (fun t ht => all t (by
    simp [OwnedTape.pieces,ht]))
  refine ⟨p,all,?_,?_,?_⟩
  · exact middle_has_original_bytes files site pre line
      (rawOf p.header) (rawOf p.receiver)
      (rawOf p.field ++ rawOf p.separator ++ rawOf p.argument) sl
      (by simpa [String.append_assoc] using spelling) recvBytes
  · exact middle_has_original_bytes files site pre line
      (rawOf p.header ++ rawOf p.receiver) (rawOf p.field)
      (rawOf p.separator ++ rawOf p.argument) sl
      (by simpa [String.append_assoc] using spelling) fieldBytes
  · exact middle_has_original_bytes files site pre line
      (rawOf p.header ++ rawOf p.receiver ++ rawOf p.field ++ rawOf p.separator)
      (rawOf p.argument) "" sl (by simpa using spelling) argBytes

#print axioms middle_has_original_bytes
#print axioms one_call_three_windows

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
