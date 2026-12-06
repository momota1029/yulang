import NativeLineExtent666

namespace Dots.I137.C666.DocJudge

structure BlockContext where
  afterOpen : Bool
  atLineStart : Bool
  indent : Nat
  base : Nat
  deriving DecidableEq, Repr

inductive BlockDecision where
  | close (lo hi : Nat)
  | text
  | missing (lo hi : Nat)
  deriving DecidableEq, Repr

def BlockContext.active (c : BlockContext) : Bool :=
  c.afterOpen && c.atLineStart && decide (c.indent = c.base)

def closeSuffix (s : List Char) : Bool :=
  let t := s.dropWhile horizontal
  newlineHead t || t.isEmpty

def closeSuffixBytes (s : List UInt8) : Bool :=
  let t := s.dropWhile byteHorizontal
  byteNewlineHead t || t.isEmpty

def charBlockClose (s : List Char) (origin : Nat) (c : BlockContext) : BlockDecision :=
  if s.isEmpty && c.afterOpen then .missing origin origin
  else if c.active && decide (3 ≤ (s.takeWhile hyphen).length) && closeSuffix (s.drop 3)
  then .close origin (origin+3)
  else .text

def rawBlockClose (s : List UInt8) (origin : Nat) (c : BlockContext) : BlockDecision :=
  if s.isEmpty && c.afterOpen then .missing origin origin
  else if c.active && decide (3 ≤ (s.takeWhile byteHyphen).length) && closeSuffixBytes (s.drop 3)
  then .close origin (origin+3)
  else .text

theorem encode_empty (s : List Char) : (encode s).isEmpty = s.isEmpty := by
  cases s with
  | nil => rfl
  | cons a r =>
    cases h : String.utf8EncodeChar a with
    | nil => exact False.elim (char_encoding_nonempty a h)
    | cons v vs => simp [encode,h]

theorem close_suffix_matches (s : List Char) :
    closeSuffixBytes (encode s) = closeSuffix s := by
  simp only [closeSuffixBytes,closeSuffix,
    (encode_selected_prefix horizontal byteHorizontal horizontal_codec_agrees s).2,
    newline_codec_agrees, encode_empty]

theorem encode_drop_ascii_run (s : List Char) (n : Nat)
    (h : n ≤ (s.takeWhile hyphen).length) : (encode s).drop n = encode (s.drop n) := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    cases s with
    | nil => simp at h
    | cons a r =>
      by_cases has : hyphen a = true
      · have ea : a = '-' := by simpa [hyphen] using has
        subst a
        have smaller : k ≤ (r.takeWhile hyphen).length := by
          simpa [hyphen] using h
        change (45 :: encode r).drop (k+1) = encode (r.drop k)
        exact ih r smaller
      · have no : hyphen a = false := Bool.eq_false_iff.mpr has
        simp [no] at h

theorem raw_block_close_agrees (s : List Char) (o : Nat) (c : BlockContext) :
    rawBlockClose (encode s) o c = charBlockClose s o c := by
  unfold rawBlockClose charBlockClose
  rw [encode_empty,run_lengths_on_bytes]
  by_cases h : 3 ≤ (s.takeWhile hyphen).length
  · rw [encode_drop_ascii_run s 3 h, close_suffix_matches]
  · simp [h]

theorem native_block_close_agrees (s : String) (o : Nat) (c : BlockContext) :
    rawBlockClose s.toUTF8.data.toList o c = charBlockClose s.toList o c := by
  rw [raw_bytes_are_encoded,raw_block_close_agrees]

/-- EOF after the opening line gives a zero-width missing delimiter even if
there is no physical-line-start claim at this observation. -/
theorem empty_after_open_precedes_context (o : Nat) (c : BlockContext) (h : c.afterOpen = true) :
    rawBlockClose [] o c = .missing o o := by simp [rawBlockClose,h]

theorem strict_close_has_equal_column (s : List UInt8) (o lo hi : Nat) (c : BlockContext)
    (h : rawBlockClose s o c = .close lo hi) :
    c.afterOpen = true ∧ c.atLineStart = true ∧ c.indent = c.base ∧ lo = o ∧ hi = o+3 := by
  unfold rawBlockClose at h
  split at h
  · contradiction
  · split at h
    · rename_i evidence
      have bc : c.afterOpen = true ∧ c.atLineStart = true ∧ c.indent = c.base := by
        simp [BlockContext.active,Bool.and_eq_true] at evidence
        exact ⟨evidence.1.1.1.1,evidence.1.1.1.2,evidence.1.1.2⟩
      cases h
      exact ⟨bc.1,bc.2.1,bc.2.2,rfl,rfl⟩
    · contradiction

/-- The chunk projection reports a terminator only for a concrete committed
close. Missing itself is a separate result, not a zero-width terminator. -/
def committedClose (dec : BlockDecision) : Option (Nat × Nat) :=
  match dec with
  | .close lo hi => some (lo,hi)
  | _ => none

theorem no_committed_chunk_at_missing_eof (o : Nat) (c : BlockContext) (h : c.afterOpen = true) :
    committedClose (rawBlockClose [] o c) = none := by
  rw [empty_after_open_precedes_context o c h]
  rfl

#print axioms encode_empty
#print axioms close_suffix_matches
#print axioms encode_drop_ascii_run
#print axioms raw_block_close_agrees
#print axioms native_block_close_agrees
#print axioms empty_after_open_precedes_context
#print axioms strict_close_has_equal_column
#print axioms no_committed_chunk_at_missing_eof

end Dots.I137.C666.DocJudge
