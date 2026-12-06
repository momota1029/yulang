import DocMarkerBytes666
import RustOffset666

namespace Dots.I137.C666.DocJudge

theorem raw_bytes_are_encoded (s : String) : s.toUTF8.data.toList = encode s.toList := by
  have h := encode_toByteArray s.toList
  rw [String.ofList_toList] at h
  have q := congrArg (fun b : ByteArray => b.data.toList) h
  simpa [List.data_toByteArray] using q.symm

theorem native_prefix_matches_judge (s : String) (origin : Nat) (p : Position) :
    fromBytePrefix s.toUTF8.data.toList origin p = full s.toList origin p := by
  rw [raw_bytes_are_encoded,byte_judge_agrees]

theorem native_owned_prefix_matches_judge (a b : String) (origin : Nat) (p : Position) :
    partsFromBytes a.toUTF8.data.toList b.toUTF8.data.toList origin p =
    byParts a.toList b.toList origin p := by
  rw [raw_bytes_are_encoded,raw_bytes_are_encoded,parts_agree_on_utf8]

#print axioms raw_bytes_are_encoded
#print axioms native_prefix_matches_judge
#print axioms native_owned_prefix_matches_judge

end Dots.I137.C666.DocJudge
