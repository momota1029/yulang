import Std

namespace Dots.I134.C664

/-- Copied from the retained labelKey source equation. Digits are 1 through
256, zero is reserved to mean the empty byte sequence at the root. -/
def encode (bytes : List UInt8) : Nat :=
  bytes.foldl (fun n b => 257 * n + b.toNat + 1) 0

def decode (n : Nat) : Option (List UInt8) :=
  if _hn : n = 0 then some []
  else if n % 257 = 0 then none
  else do
    let rest ← decode (n / 257)
    return rest ++ [UInt8.ofNat (n % 257 - 1)]
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero _hn) (by decide)

theorem step (xs : List UInt8) (x : UInt8) :
    encode (xs ++ [x]) = 257 * encode xs + x.toNat + 1 := by
  simp [encode, List.foldl_append]

theorem digit_lt (x : UInt8) : x.toNat < 256 := by
  exact x.toFin.isLt

theorem encode_step_nonzero (n : Nat) (x : UInt8) : 257*n+x.toNat+1 ≠ 0 := by
  omega

theorem decode_step (n : Nat) (x : UInt8) :
    decode (257 * n + x.toNat + 1) =
      (decode n).map (fun xs => xs ++ [x]) := by
  have hr := digit_lt x
  have rem : (257*n+x.toNat+1) % 257 = x.toNat + 1 := by omega
  have div : (257*n+x.toNat+1) / 257 = n := by omega
  rw [decode]
  simp [rem, div, Option.map]
  cases decode n <;> rfl

theorem decode_encode (bytes : List UInt8) :
    decode (encode bytes) = some bytes := by
  suffices forallRev : ∀ xs : List UInt8, decode (encode xs.reverse) = some xs.reverse by
    simpa using forallRev bytes.reverse
  intro xs
  induction xs with
  | nil => rw [List.reverse_nil, encode, List.foldl_nil, decode]; simp
  | cons x xs ih =>
      rw [List.reverse_cons, step, decode_step, ih]
      rfl

theorem encode_decode (n : Nat) (bytes : List UInt8) (h : decode n = some bytes) :
    encode bytes = n := by
  induction n using Nat.strongRecOn generalizing bytes with
  | ind n ih =>
    rw [decode] at h
    split at h
    · rename_i isZero
      subst n
      cases h
      rfl
    · rename_i nz
      split at h
      · contradiction
      · rename_i nonzero
        cases dec : decode (n / 257) with
        | none => simp [dec] at h
        | some xs =>
          have hx := ih (n / 257) (Nat.div_lt_self (Nat.pos_of_ne_zero nz) (by decide)) xs dec
          simp [dec] at h
          subst bytes
          rw [step, hx]
          have range : n % 257 < 257 := Nat.mod_lt _ (by decide)
          have asNat : (UInt8.ofNat (n % 257 - 1)).toNat = n % 257 - 1 := by
            change (UInt8.ofNat (n % 257 - 1)).toFin.val = n % 257 - 1
            change (n % 257 - 1) % 256 = n % 257 - 1
            exact Nat.mod_eq_of_lt (by omega)
          rw [asNat]
          omega

theorem decode_exact (n : Nat) (bs : List UInt8) :
    decode n = some bs ↔ encode bs = n :=
  ⟨encode_decode n bs, fun h => h ▸ decode_encode bs⟩

theorem nonempty_zero_digit_rejected (n : Nat) (h : 0 < n) (hz : n % 257 = 0) :
    decode n = none := by
  rw [decode]
  simp [Nat.ne_of_gt h, hz]

/-- Statement identical to the existing type-level key formula. -/
def originalLabelFormula (name : String) : Nat :=
  name.toUTF8.data.foldl (fun n b => 257 * n + b.toNat + 1) 0

def decodeLabel (n : Nat) : Option String := do
  let bs ← decode n
  String.fromUTF8? ⟨bs.toArray⟩

theorem originalFormula_uses_byte_encode (s : String) :
    originalLabelFormula s = encode s.toUTF8.data.toList := by
  exact (Array.foldl_toList _).symm

theorem decodeLabel_of_source (s : String) :
    decodeLabel (originalLabelFormula s) = some s := by
  rw [originalFormula_uses_byte_encode]
  simp only [decodeLabel, decode_encode]
  change String.fromUTF8? s.toByteArray = some s
  rw [String.fromUTF8?, dite_eq_left s.isValidUTF8]
  congr

theorem decodeLabel_sound (n : Nat) (s : String) (h : decodeLabel n = some s) :
    originalLabelFormula s = n := by
  cases hd : decode n with
  | none => simp [decodeLabel, hd] at h
  | some bs =>
      simp only [decodeLabel, hd] at h
      change String.fromUTF8? ⟨bs.toArray⟩ = some s at h
      rw [String.fromUTF8?] at h
      split at h
      · cases h
        rw [originalFormula_uses_byte_encode]
        change encode bs = n
        exact encode_decode n bs hd
      · contradiction

theorem decodeLabel_exact (n : Nat) (s : String) :
    decodeLabel n = some s ↔ originalLabelFormula s = n :=
  ⟨decodeLabel_sound n s, fun h => h ▸ decodeLabel_of_source s⟩

theorem canonical_labels_same_iff (s t : String) :
    originalLabelFormula s = originalLabelFormula t ↔ s = t := by
  constructor
  · intro h
    have e := congrArg decodeLabel h
    simpa only [decodeLabel_of_source, Option.some.injEq] using e
  · intro h
    rw [h]

#print axioms decode_step
#print axioms decode_encode
#print axioms encode_decode
#print axioms decode_exact
#print axioms nonempty_zero_digit_rejected
#print axioms originalFormula_uses_byte_encode
#print axioms decodeLabel_of_source
#print axioms decodeLabel_sound
#print axioms decodeLabel_exact
#print axioms canonical_labels_same_iff
end Dots.I134.C664
