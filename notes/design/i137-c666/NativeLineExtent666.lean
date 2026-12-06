import NativeDocMarker666

namespace Dots.I137.C666.DocJudge

/-- A selected ordinary document line, unlike a block opener, owns exactly two
physical hyphens. This derives the consumed ASCII prefix rather than accepting
it as an unrelated caller-supplied witness. -/
theorem line_requires_two_hyphens (s : List Char) (origin : Nat) (m : Marker)
    (h : full s origin (.lineStart 0) = some m) (line : m.kind = .line) :
    s.takeWhile hyphen = ['-', '-'] := by
  have length : (s.takeWhile hyphen).length = 2 := by
    unfold full decideMarker at h
    split at h
    · contradiction
    · split at h
      · split at h
        · cases h
          contradiction
        · contradiction
      · split at h
        · assumption
        · contradiction
  have allH := all_taken_hyphens s
  generalize e : s.takeWhile hyphen = pref at length allH ⊢
  cases pref with
  | nil => simp at length
  | cons a rest =>
    cases rest with
    | nil => simp at length
    | cons b more =>
      have hm : more = [] := by
        apply List.eq_nil_of_length_eq_zero
        simp only [List.length_cons] at length
        omega
      subst more
      simpa [hyphen] using allH

theorem line_drop_two_exact (s : List Char) (origin : Nat) (m : Marker)
    (h : full s origin (.lineStart 0) = some m) (line : m.kind = .line) :
    s = ['-', '-'] ++ s.drop 2 := by
  have hh := line_requires_two_hyphens s origin m h line
  have hd : s.takeWhile hyphen ++ s.dropWhile hyphen = s := List.takeWhile_append_dropWhile
  rw [hh] at hd
  have e := congrArg (List.drop 2) hd
  change s.dropWhile hyphen = s.drop 2 at e
  rw [e] at hd
  exact hd.symm

theorem drop_two_native_bytes (s : List Char) (origin : Nat) (m : Marker)
    (h : full s origin (.lineStart 0) = some m) (line : m.kind = .line) :
    (encode s).drop 2 = encode (s.drop 2) := by
  have e := congrArg (fun x => (encode x).drop 2) (line_drop_two_exact s origin m h line)
  change (encode s).drop 2 = (45 :: 45 :: encode (s.drop 2)).drop 2 at e
  exact e

/-- Native-byte model without hypothetical ownership or a pre-trimmed body.
The returned intervals include the marker but do not own the physical break. -/
def nativeLineExtent (b : List UInt8) (origin : Nat) : Option LineExtent := do
  let m ← fromBytePrefix b origin (.lineStart 0)
  if m.kind = .line then
    let rawBody := b.drop 2
    let z := origin + 2 + (rustByteOffset rawBody).getD rawBody.length
    some ⟨m,origin+2,z,z,z⟩
  else none

theorem encode_width (s : List Char) : (encode s).length = utf8Width s := by
  have eq := congrArg ByteArray.size (encode_toByteArray s)
  change (encode s).toByteArray.size = (String.ofList s).toByteArray.size at eq
  simpa only [List.size_toByteArray,String.size_toByteArray,utf8Width] using eq

theorem default_raw_offset (s : List Char) :
    (rustByteOffset (encode s)).getD (encode s).length = utf8Width (splitPhysical s).1 := by
  have eq := rust_offset_or_full_width s
  rw [raw_bytes_are_encoded,String.toList_ofList] at eq
  simpa only [encode_width,utf8Width] using eq

theorem byte_extent_matches (s : List Char) (origin : Nat) :
    nativeLineExtent (encode s) origin = lineExtent s origin := by
  cases h : full s origin (.lineStart 0) with
  | none => simp [nativeLineExtent,lineExtent,byte_judge_agrees,h]
  | some m =>
    by_cases line : m.kind = .line
    · rw [confirmed_line_extent s origin m h line]
      simp [nativeLineExtent,byte_judge_agrees,h,line,drop_two_native_bytes s origin m h line,
        default_raw_offset]
    · simp [nativeLineExtent,lineExtent,byte_judge_agrees,h,line]

theorem native_string_extent_matches (s : String) (origin : Nat) :
    nativeLineExtent s.toUTF8.data.toList origin = lineExtent s.toList origin := by
  rw [raw_bytes_are_encoded,byte_extent_matches]

-- A negative result is also matched: neither representation creates a line extent
-- from a malformed strict opener or a valid block opener.
theorem block_marker_not_native_line (s : String) (origin : Nat) (m : Marker)
    (h : fromBytePrefix s.toUTF8.data.toList origin (.lineStart 0) = some m)
    (block : m.kind = .blockOpen) : nativeLineExtent s.toUTF8.data.toList origin = none := by
  unfold nativeLineExtent
  rw [h]
  simp [block]

#print axioms line_requires_two_hyphens
#print axioms line_drop_two_exact
#print axioms drop_two_native_bytes
#print axioms encode_width
#print axioms default_raw_offset
#print axioms byte_extent_matches
#print axioms native_string_extent_matches
#print axioms block_marker_not_native_line

end Dots.I137.C666.DocJudge
