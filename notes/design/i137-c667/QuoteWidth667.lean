import NativeLineExtent666

namespace Dots.I137.C667.Quotes
open Dots.I137.C666.DocJudge

inductive Mode where
  | normal
  | heredoc (count : Nat)
  deriving DecidableEq, Repr

def quote (c : Char) : Bool := c == '"'
def byteQuote (b : UInt8) : Bool := b == 34

def consumeOpener : Nat → Option (Nat × Mode)
  | 0 => none
  | 1 | 2 => some (1,.normal)
  | k+3 => some (k+3,.heredoc (k+3))

def acceptedClose (mode : Mode) (width : Nat) : Option Nat :=
  match mode with
  | .normal => if width = 0 then none else some 1
  | .heredoc n => if width = n then some n else none

def opaqueReadWidth (mode : Mode) (width : Nat) : Nat :=
  match mode with | .normal => if width = 0 then 0 else 1 | .heredoc _ => width

def quoteRun (s : List Char) : Nat := (s.takeWhile quote).length
def rawQuoteRun (s : List UInt8) : Nat := (s.takeWhile byteQuote).length

theorem quote_codec_agrees (c : Char) :
    (String.utf8EncodeChar c).all (fun b => byteQuote b == quote c) = true := by
  by_cases h : c = '"'
  · subst c
    rfl
  · simp only [List.all_eq_true]
    intro v hv
    have no : v ≠ 34 := by
      intro e
      subst v
      exact h (Char.toNat_inj.mp (small_input_byte_character c 34 (by decide) hv))
    rw [byteQuote,quote,beq_eq_false_iff_ne.mpr no,beq_eq_false_iff_ne.mpr h]
    rfl

theorem exact_quote_prefix (cs : List Char) :
    (encode cs).takeWhile byteQuote = List.replicate (quoteRun cs) 34 ∧
      (encode cs).dropWhile byteQuote = encode (cs.dropWhile quote) := by
  have pref := encode_selected_prefix quote byteQuote quote_codec_agrees cs
  rw [pref.1,pref.2,quoteRun]
  refine ⟨?_,rfl⟩
  clear pref
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases qc : c = '"'
    · subst c
      have f : quote '"' = true := rfl
      simp only [List.takeWhile_cons,f,ite_true,List.length_cons,List.replicate_succ]
      change 34::encode (cs.takeWhile quote) = 34::List.replicate (cs.takeWhile quote).length 34
      rw [ih]
    · have f : quote c = false := beq_eq_false_iff_ne.mpr qc
      simp [f]
      rfl

theorem raw_run_native (s : String) : rawQuoteRun s.toUTF8.data.toList = quoteRun s.toList := by
  rw [raw_bytes_are_encoded,rawQuoteRun,(exact_quote_prefix s.toList).1,List.length_replicate]

theorem raw_opener_and_close_agree (s : String) (m : Mode) :
    consumeOpener (rawQuoteRun s.toUTF8.data.toList) = consumeOpener (quoteRun s.toList) ∧
    acceptedClose m (rawQuoteRun s.toUTF8.data.toList) = acceptedClose m (quoteRun s.toList) := by
  rw [raw_run_native]
  exact ⟨rfl,rfl⟩

theorem accepted_double_opener_leaves_one (z : List Char) (q : quoteRun z = 2) :
    consumeOpener (quoteRun z) = some (1,.normal) ∧
      acceptedClose .normal (quoteRun z-1) = some 1 := by simp [q,consumeOpener,acceptedClose]

theorem opener_heredoc_has_at_least_three (w k n : Nat)
    (got : consumeOpener w = some (k,.heredoc n)) : 3 ≤ n ∧ w = n ∧ k = n := by
  cases w with
  | zero => simp [consumeOpener] at got
  | succ w =>
    cases w with
    | zero => simp [consumeOpener] at got
    | succ w =>
      cases w with
      | zero => simp [consumeOpener] at got
      | succ w =>
        simp [consumeOpener] at got
        omega

theorem exact_heredoc_close_only (n width used : Nat) :
    acceptedClose (.heredoc n) width = some used ↔ width = n ∧ used = n := by
  by_cases h : width = n <;> simp [acceptedClose,h,eq_comm]

theorem wrong_run_is_opaque_payload_not_terminator (n width : Nat) (different : width ≠ n) :
    acceptedClose (.heredoc n) width = none ∧ opaqueReadWidth (.heredoc n) width = width := by
  simp [acceptedClose,different,opaqueReadWidth]

#print axioms quote_codec_agrees
#print axioms exact_quote_prefix
#print axioms raw_run_native
#print axioms raw_opener_and_close_agree
#print axioms accepted_double_opener_leaves_one
#print axioms opener_heredoc_has_at_least_three
#print axioms exact_heredoc_close_only
#print axioms wrong_run_is_opaque_payload_not_terminator

end Dots.I137.C667.Quotes
