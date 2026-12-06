import TerminalSeam661

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661

open I137Terminal661
def literalSite661 (path : String) (row : Nat) (left line : String) : FileSite :=
  ⟨path,row,left.toUTF8.size,left.toUTF8.size + line.toUTF8.size⟩

private theorem slice_middle (a b c : ByteArray) :
    (a ++ b ++ c).extract a.size (a.size+b.size) = b := by
  calc
    _ = (b ++ c).extract 0 b.size := by
      simpa [ByteArray.append_assoc] using
        (ByteArray.extract_append_size_add (a := a) (b := b ++ c) (i := 0) (j := b.size))
    _ = b := ByteArray.extract_append_eq_left rfl

/-- A witness can be assembled from an original file's exact byte
decomposition. This lemma does not pass that witness to the checker. -/
theorem constructed_slices661 (files : List OriginalFile) (f : OriginalFile)
    (row : Nat) (left line : String)
    (found : files.filter (fun x => x.path == f.path) = [f])
    (orig : f.bytes = (left ++ line ++ "\n").toUTF8) (nonempty : line ≠ "") :
    SlicesWritten files (literalSite661 f.path row left line) left line := by
  have bytes : f.bytes = left.toUTF8 ++ line.toUTF8 ++ "\n".toUTF8 := by
    rw [orig]
    simp only [String.toUTF8_eq_toByteArray,String.toByteArray_append]
  have sz : f.bytes.size = left.toUTF8.size + line.toUTF8.size + 1 := by
    rw [bytes,ByteArray.size_append,ByteArray.size_append]
    rfl
  have nz : 0 < line.toUTF8.size := by
    apply Nat.pos_of_ne_zero
    intro he
    apply nonempty
    exact String.isEmpty_iff.mp (String.isEmpty_iff_utf8ByteSize_eq_zero.mpr
      (by simpa only [String.toUTF8_eq_toByteArray,String.size_toByteArray] using he))
  refine ⟨f,found,⟨by simp only [literalSite661]; omega,sz.symm,?_⟩,?_,?_⟩
  · simp only [literalSite661]
    rw [sz,bytes]
    exact ByteArray.extract_append_eq_right (by rw [ByteArray.size_append])
      (by rw [ByteArray.size_append]; rfl)
  · have firstBytes : f.bytes.extract 0 left.toUTF8.size = left.toUTF8 := by
      rw [bytes,ByteArray.append_assoc]
      exact ByteArray.extract_append_eq_left rfl
    change Decodes (f.bytes.extract 0 left.toUTF8.size) left
    rw [firstBytes]
    exact ⟨decodeRound _,rfl⟩
  · have secondBytes : f.bytes.extract left.toUTF8.size
        (left.toUTF8.size + line.toUTF8.size) = line.toUTF8 := by
      rw [bytes]
      exact slice_middle _ _ _
    change Decodes (f.bytes.extract left.toUTF8.size (left.toUTF8.size + line.toUTF8.size)) line
    rw [secondBytes]
    exact ⟨decodeRound _,rfl⟩
where
  decodeRound (s : String) : String.fromUTF8? s.toUTF8 = some s := by
    change String.fromUTF8? s.toByteArray = _
    unfold String.fromUTF8?
    rw [dite_eq_left s.isValidUTF8]
    cases s
    rfl

/-- No alternative pair of bytes chosen on the same path can repair a
bad terminal prefix or a bad terminal argument exactly at that path. -/
theorem reject_other_anchors661 (files : List OriginalFile) (fixed : FileSite)
    (left line : String) (slices : SlicesWritten files fixed left line)
    (lastLF : left.toList.getLast? = some '\n') (one : '\n' ∉ line.toList)
    (bad : ¬ I137Prefix661.RootWritten left.toList ∨ ¬ ByteLineWritten line)
    (site : FileSite) (same : site.path = fixed.path) :
    ¬ AtWritten files site := by
  rintro ⟨p,l,read,root,good⟩
  obtain ⟨rfl,rfl⟩ := terminal_pair_unique files site fixed same p l left line
    read slices root.1 lastLF (written_line_no_LF good) one
  exact bad.elim (fun no => no root) (fun no => no good)

/-- Rejection for the input and diagnostic packet, not just the known
physical slice. The caller does not need to guess which offset the old
packer would have produced, nor to construct any old diagnostic. -/
theorem rejects_bad_terminal661 (files : List OriginalFile) (q : OriginalOccurrence)
    (fixed : FileSite) (left line : String)
    (slices : SlicesWritten files fixed left line) (same : q.path = fixed.path)
    (lastLF : left.toList.getLast? = some '\n') (one : '\n' ∉ line.toList)
    (bad : ¬ I137Prefix661.RootWritten left.toList ∨ ¬ ByteLineWritten line) (ds : List MethodFault) :
    checkPilot661 files q (.staticRejected ds) = false := by
  apply (Bool.not_eq_true _).mp
  intro h
  obtain ⟨_,p,read,atSite⟩ := (diagnostic_iff files q ds).mp h
  have owner : p.call.path = q.path := by
    obtain ⟨e,_,written⟩ := read
    obtain ⟨sc,_,_,_,_,_,_,eq⟩ := written
    rw [eq]
    rfl
  exact reject_other_anchors661 files fixed left line slices lastLF one bad p.call
    (owner.trans same) atSite

#print axioms constructed_slices661
#print axioms reject_other_anchors661
#print axioms rejects_bad_terminal661

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
