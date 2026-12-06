import OriginalItem666

namespace Dots.I137.C666.Extent

def claimedBytes (past next : List String) (payload : String) : ByteArray :=
  (String.join past).toUTF8 ++ (String.join next).toUTF8 ++ payload.toUTF8

def receiptAt (start : Nat) (past next : List String) (payload : String) : Extent :=
  let lead := start+size past+size next
  let hi := lead+payload.utf8ByteSize
  ⟨⟨start,hi⟩,⟨start,lead⟩,⟨start+size past,lead⟩,⟨lead,hi⟩⟩

theorem claimedBytes_width (past next : List String) (body : String) :
    (claimedBytes past next body).size = size past+size next+body.utf8ByteSize := by
  simp [claimedBytes,ByteArray.size_append,String.toUTF8_eq_toByteArray,String.size_toByteArray,joined_width]

/-- Existential witnesses come from the input file's bytes, not external
cached syntax coordinates. These are local authored partitions, not a rule
for determining the lexer/parser owner. -/
def AuthoredSlice (raw : ByteArray) (past next : List String) (body : String)
    (successor : Nat) (record : Extent) : Prop :=
  ∃ before after : ByteArray,
    raw = before ++ claimedBytes past next body ++ after ∧
    successor = before.size+(claimedBytes past next body).size ∧
    record = receiptAt before.size past next body

def certifySlice (raw : ByteArray) (past next : List String) (body : String)
    (successor : Nat) : Option Extent :=
  let occupied := claimedBytes past next body
  let start := successor-occupied.size
  if occupied.size ≤ successor ∧ successor ≤ raw.size ∧
      raw.extract start successor = occupied then
    fromParts (past++next) past.length body successor
  else none

private theorem middle (a b c : ByteArray) :
    (a++b++c).extract a.size (a.size+b.size) = b := by
  rw [← ByteArray.size_append, ByteArray.extract_append_size_left, ByteArray.size_append]
  exact ByteArray.extract_append_eq_right rfl rfl

private theorem divideRaw (x : ByteArray) (a b : Nat) (hab : a ≤ b) (hb : b ≤ x.size) :
    x = x.extract 0 a ++ x.extract a b ++ x.extract b x.size := by
  calc
    x = x.extract 0 x.size := ByteArray.extract_zero_size.symm
    _ = x.extract 0 b ++ x.extract b x.size :=
      ByteArray.extract_eq_extract_append_extract b (Nat.zero_le _) hb
    _ = _ := by rw [ByteArray.extract_eq_extract_append_extract (a := x) a (Nat.zero_le _) hab]

theorem certify_exact_raw (raw : ByteArray) (past next : List String) (body : String)
    (s : Nat) (r : Extent) :
    certifySlice raw past next body s = some r ↔ AuthoredSlice raw past next body s r := by
  let bytes := claimedBytes past next body
  by_cases good : bytes.size ≤ s ∧ s ≤ raw.size ∧ raw.extract (s-bytes.size) s = bytes
  · constructor
    · intro result
      rw [certifySlice,ite_eq_left good] at result
      let a := s-bytes.size
      have hab : a ≤ s := by dsimp [a]; omega
      have sz : (raw.extract 0 a).size = a := by
        simp [ByteArray.size_extract,Nat.min_eq_left (Nat.le_trans hab good.2.1)]
      have joined : a+bytes.size=s := by dsimp [a]; omega
      have eq : s = a+size past+size next+body.utf8ByteSize := by
        have w : bytes.size = size past+size next+body.utf8ByteSize :=
          claimedBytes_width past next body
        omega
      rw [eq, exact_partition,Option.some.injEq] at result
      refine ⟨raw.extract 0 a, raw.extract s raw.size, ?_, ?_, ?_⟩
      · exact (divideRaw raw a s hab good.2.1).trans
          (by rw [show raw.extract a s = bytes from good.2.2])
      · rw [sz]
        exact joined.symm
      · simpa [sz,receiptAt] using result.symm
    · rintro ⟨before,after,rawEq,stopEq,rr⟩
      rw [certifySlice,ite_eq_left good,stopEq,claimedBytes_width,rr]
      simpa [receiptAt,Nat.add_assoc] using exact_partition past next body before.size
  · constructor
    · intro h
      rw [certifySlice,ite_eq_right good] at h
      contradiction
    · rintro ⟨a,b,rawEq,stopEq,_⟩
      exfalso
      apply good
      have eqS : s=a.size+bytes.size := stopEq
      have eqA : s-bytes.size=a.size := by omega
      refine ⟨by omega,?_,?_⟩
      · rw [eqS,rawEq]
        simp [bytes,ByteArray.size_append]
      · rw [eqA,eqS,rawEq]
        exact middle a bytes b

#print axioms claimedBytes_width
#print axioms certify_exact_raw

end Dots.I137.C666.Extent
