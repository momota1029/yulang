import Init

namespace WrittenTokenPreflight575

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

theorem byte_positions_with_a_non_ascii_prefix_are_not_character_positions :
    ("束⛄int.".toUTF8.extract 6 9).data.toList = "int".toUTF8.data.toList := by
  decide +kernel

#print axioms covered_window_reads_the_middle_token
#print axioms covered_window_reads_its_last_token
#print axioms written_utf8_window_reads_the_middle_token
#print axioms byte_positions_with_a_non_ascii_prefix_are_not_character_positions
end WrittenTokenPreflight575
