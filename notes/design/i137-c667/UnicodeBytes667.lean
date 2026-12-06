import UnicodeEscape667

namespace Dots.I137.C667.Quotes
open Dots.I137.C666.DocJudge

def rawHex (b : UInt8) : Bool :=
  decide ((48 ≤ b.toNat ∧ b.toNat ≤ 57) ∨
    (65 ≤ b.toNat ∧ b.toNat ≤ 70) ∨ (97 ≤ b.toNat ∧ b.toNat ≤ 102))

theorem byte_hex_low (b : UInt8) (yes : rawHex b = true) :
    b.toBitVec.getLsbD 7 = false := by
  simp only [rawHex,decide_eq_true_eq] at yes
  rw [← BitVec.testBit_toNat]
  apply Nat.testBit_lt_two_pow
  change b.toNat < 128
  omega

theorem scalar_hex_ascii (c : Char) (yes : asciiHex c = true) :
    c.utf8Size = 1 := by
  simp only [asciiHex,decide_eq_true_eq] at yes
  apply Char.utf8Size_eq_one_iff.mpr
  rw [UInt32.le_iff_toNat_le]
  change c.toNat ≤ 127
  omega

theorem hex_codec_exact (c : Char) :
    (String.utf8EncodeChar c).all (fun b => rawHex b == asciiHex c) = true := by
  apply List.all_eq_true.mpr
  intro b member
  by_cases h : rawHex b = true
  · have eq := small_input_byte_character c b (byte_hex_low b h) member
    have same : asciiHex c = rawHex b := by simp only [asciiHex,rawHex,eq]
    rw [same,h]
    rfl
  · have hf : rawHex b = false := Bool.eq_false_iff.mpr h
    have no : asciiHex c = false := by
      apply Bool.eq_false_iff.mpr
      intro hc
      have size := scalar_hex_ascii c hc
      rw [String.utf8EncodeChar_eq_singleton size,List.mem_singleton] at member
      have max : c.toNat < 256 := by
        have a := (Char.utf8Size_eq_one_iff).mp size
        rw [UInt32.le_iff_toNat_le] at a
        change c.val.toNat < 256
        have bv : (127 : UInt32).toNat = 127 := rfl
        omega
      have same : b.toNat = c.toNat := by
        rw [member,UInt32.toNat_toUInt8]
        change c.toNat % 256 = c.toNat
        exact Nat.mod_eq_of_lt max
      have s : rawHex b = asciiHex c := by simp only [rawHex,asciiHex,same]
      rw [s,hc] at h
      exact h rfl
    rw [hf,no]
    rfl

theorem native_hex_prefix (s : String) :
    s.toUTF8.data.toList.takeWhile rawHex = encode (s.toList.takeWhile asciiHex) ∧
    s.toUTF8.data.toList.dropWhile rawHex = encode (s.toList.dropWhile asciiHex) := by
  rw [raw_bytes_are_encoded]
  exact encode_selected_prefix asciiHex rawHex hex_codec_exact s.toList

theorem escape_native_partition (m : Mode) (s : String) :
    let p := unicodeBody m s.toList
    encode p.hex ++ encode p.malformed ++ encode p.brace ++ encode p.rest =
      s.toUTF8.data.toList := by
  intro p
  have e := congrArg encode (unicode_reconstruction m s.toList)
  rw [raw_bytes_are_encoded]
  simpa [p,encode] using e

inductive PieceKind where | hex | error | brace | missingHex | missingClose
  deriving DecidableEq, Repr

structure PartRange where
  kind : PieceKind
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

/-- These are byte coordinates of the local escape payload only. A parent's
missing delimiter may separately occur at the same byte point. -/
def localEvents (p : UnicodeLocal) (origin : Nat) : List PartRange :=
  let h := origin + utf8Width p.hex
  let e := h + utf8Width p.malformed
  let z := e + utf8Width p.brace
  (if p.hex.isEmpty then [] else [⟨.hex,origin,h⟩]) ++
  (if p.malformed.isEmpty then [] else [⟨.error,h,e⟩]) ++
  (if p.missingHex then [⟨.missingHex,h,h⟩] else []) ++
  (if p.brace.isEmpty then [] else [⟨.brace,e,z⟩]) ++
  (if p.missingClose then [⟨.missingClose,e,e⟩] else [])

theorem local_missing_events_independent_at_eof (m : Mode) (origin : Nat) :
    localEvents (unicodeBody m []) origin =
    [⟨.missingHex,origin,origin⟩,⟨.missingClose,origin,origin⟩] := by
  rw [immediate_eof_has_two_missing_slots]
  simp [localEvents,utf8Width]

theorem local_immediate_brace_owns_one_byte (m : Mode) (origin : Nat) (tail : List Char) :
    localEvents (unicodeBody m ('}'::tail)) origin =
    [⟨.missingHex,origin,origin⟩,⟨.brace,origin,origin+1⟩] := by
  rw [empty_brace_adds_only_missing_hex]
  simp [localEvents,utf8Width]
  rfl

theorem positive_width_for_any_nonempty_error (xs : List Char) (neq : xs ≠ []) :
    0 < utf8Width xs := by
  rw [← encode_width]
  cases xs with
  | nil => exact False.elim (neq rfl)
  | cons c cs =>
    have h := Char.utf8Size_pos c
    change 0 < (String.utf8EncodeChar c ++ encode cs).length
    simp only [List.length_append,String.length_utf8EncodeChar]
    omega

theorem local_error_range_positive (p : UnicodeLocal) (origin : Nat)
    (neq : p.malformed ≠ []) :
    let start := origin + utf8Width p.hex
    let stop := start + utf8Width p.malformed
    ⟨PieceKind.error,start,stop⟩ ∈ localEvents p origin ∧ start < stop := by
  have h := positive_width_for_any_nonempty_error p.malformed neq
  have nonEmpty : p.malformed.isEmpty = false :=
    Bool.eq_false_iff.mpr (fun q => neq (List.isEmpty_iff.mp q))
  simp [localEvents,nonEmpty,h]

#print axioms byte_hex_low
#print axioms scalar_hex_ascii
#print axioms hex_codec_exact
#print axioms native_hex_prefix
#print axioms escape_native_partition
#print axioms local_missing_events_independent_at_eof
#print axioms local_immediate_brace_owns_one_byte
#print axioms positive_width_for_any_nonempty_error
#print axioms local_error_range_positive

end Dots.I137.C667.Quotes
