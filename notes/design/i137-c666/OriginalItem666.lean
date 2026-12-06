import ItemExtent666

namespace Dots.I137.C666.Extent

theorem joined_width (xs : List String) : (String.join xs).utf8ByteSize = size xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp [String.join_cons, String.utf8ByteSize_append, size] at ih ⊢
    rw [ih]

private theorem slice_right_middle (a b c : ByteArray) :
    ((a++b)++c).extract a.size (a.size+b.size) = b := by
  rw [← ByteArray.size_append,ByteArray.extract_append_size_left,ByteArray.size_append]
  exact ByteArray.extract_append_eq_right rfl rfl

/-- The raw source remains an input. An external set of alleged bytes
does not become proof of this partition unless the raw assembly holds. -/
theorem unread_exact_raw (source : ByteArray) (earlier : ByteArray)
    (handled unread : List String) (body : String) (later : ByteArray) (x : Extent)
    (assembly : source =
      (earlier ++ (String.join handled).toUTF8 ++ (String.join unread).toUTF8) ++
      (body.toUTF8 ++ later))
    (extent : fromParts (handled++unread) handled.length body
       (earlier.size+size handled+size unread+body.utf8ByteSize) = some x) :
    source.extract x.remaining.lo x.remaining.hi = (String.join unread).toUTF8 := by
  rw [exact_partition,Option.some.injEq] at extent
  subst x
  rw [assembly]
  have weights (r : List String) : (String.join r).toUTF8.size = size r := by
    simpa [String.toUTF8_eq_toByteArray,String.size_toByteArray] using joined_width r
  simpa only [ByteArray.size_append,weights] using
    slice_right_middle (earlier++(String.join handled).toUTF8)
      ((String.join unread).toUTF8) (body.toUTF8++later)

theorem raw_payload_exact (source : ByteArray) (earlier : ByteArray)
    (handled unread : List String) (body : String) (later : ByteArray) (x : Extent)
    (assembly : source =
      (earlier ++ (String.join handled).toUTF8 ++ (String.join unread).toUTF8 ++ body.toUTF8)
      ++ later)
    (extent : fromParts (handled++unread) handled.length body
       (earlier.size+size handled+size unread+body.utf8ByteSize) = some x) :
    source.extract x.payload.lo x.payload.hi = body.toUTF8 := by
  rw [exact_partition,Option.some.injEq] at extent
  subst x
  rw [assembly]
  simpa only [ByteArray.size_append,String.toUTF8_eq_toByteArray,String.size_toByteArray,joined_width] using
    slice_right_middle (earlier++(String.join handled).toUTF8++(String.join unread).toUTF8)
      body.toUTF8 later

#print axioms joined_width
#print axioms unread_exact_raw
#print axioms raw_payload_exact

end Dots.I137.C666.Extent
