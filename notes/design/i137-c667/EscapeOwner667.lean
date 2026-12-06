import OpaqueString667

namespace Dots.I137.C667.Quotes
open Dots.I137.C666.DocJudge

inductive EscapeDecision where
  | unicode
  | missingAtEof
  | missingBeforeClose
  | simple (scalar : Char) (afterLF : Bool)
  deriving DecidableEq, Repr

/-- Semantic escape entry immediately after the backslash. Unicode's body,
fence re-entry, recovery projection, and parser state are not included. -/
def escapeEntry (mode : Mode) (src : List Char) : EscapeDecision :=
  match src with
  | 'u'::'{'::_ => .unicode
  | [] => .missingAtEof
  | c::_ =>
    let count := quoteRun src
    if (acceptedClose mode count).isSome &&
        !(decide (mode = .normal) && decide (2 ≤ count)) then .missingBeforeClose
    else .simple c (c == '\n')

def readsEscapeBytes (decision : EscapeDecision) : List Char :=
  match decision with
  | .unicode => ['u','{']
  | .simple c _ => [c]
  | _ => []

theorem semantic_single_normal_quote_kept (tail : List Char)
    (width : quoteRun ('"'::tail) = 1) :
    escapeEntry .normal ('"'::tail) = .missingBeforeClose ∧
    readsEscapeBytes (escapeEntry .normal ('"'::tail)) = [] := by
  simp [escapeEntry,width,acceptedClose,readsEscapeBytes]

theorem semantic_adjacent_normal_quotes_consume_one (tail : List Char) :
    escapeEntry .normal ('"'::'"'::tail) = .simple '"' false ∧
    readsEscapeBytes (escapeEntry .normal ('"'::'"'::tail)) = ['"'] := by
  have count : 2 ≤ quoteRun ('"'::'"'::tail) := by simp [quoteRun,quote]
  have pos : quoteRun ('"'::'"'::tail) ≠ 0 := by omega
  simp [escapeEntry,acceptedClose,count,pos,readsEscapeBytes]

theorem semantic_exact_heredoc_delimiter_kept (tail : List Char) (n : Nat)
    (width : quoteRun ('"'::tail) = n) :
    escapeEntry (.heredoc n) ('"'::tail) = .missingBeforeClose ∧
    readsEscapeBytes (escapeEntry (.heredoc n) ('"'::tail)) = [] := by
  simp [escapeEntry,acceptedClose,width,readsEscapeBytes]

theorem semantic_mismatched_heredoc_target_is_one_quote (tail : List Char) (n : Nat)
    (width : quoteRun ('"'::tail) ≠ n) :
    escapeEntry (.heredoc n) ('"'::tail) = .simple '"' false := by
  simp [escapeEntry,acceptedClose,width]

theorem opaque_frame_differs_at_retained_normal_close (tail : List Char)
    (width : quoteRun ('"'::tail) = 1) :
    readsEscapeBytes (escapeEntry .normal ('"'::tail)) = [] ∧
      (hop .normal ('\\'::'"'::tail)).read = ['\\','"'] := by
  rw [escape_one_whole_scalar]
  exact ⟨(semantic_single_normal_quote_kept tail width).2,rfl⟩

theorem semantic_unicode_prefix_precedes_simple (m : Mode) (tail : List Char) :
    readsEscapeBytes (escapeEntry m ('u'::'{'::tail)) = ['u','{'] := rfl

theorem semantic_simple_cr_leaves_lf_separate (m : Mode) (tail : List Char)
    (sourceMode : m = .normal ∨ ∃ n, 3 ≤ n ∧ m = .heredoc n) :
    escapeEntry m ('\r'::'\n'::tail) = .simple '\r' false ∧
      (('\r'::'\n'::tail).drop (readsEscapeBytes (escapeEntry m ('\r'::'\n'::tail))).length) =
        '\n'::tail := by
  rcases sourceMode with rfl|⟨n,large,rfl⟩
  · simp [escapeEntry,quoteRun,quote,acceptedClose,readsEscapeBytes]
  · have h : (0 : Nat) ≠ n := by omega
    simp [escapeEntry,quoteRun,quote,acceptedClose,readsEscapeBytes,h]

theorem semantic_simple_lf_reports_after_line (m : Mode) (tail : List Char)
    (sourceMode : m = .normal ∨ ∃ n, 3 ≤ n ∧ m = .heredoc n) :
    escapeEntry m ('\n'::tail) = .simple '\n' true := by
  rcases sourceMode with rfl|⟨n,large,rfl⟩
  · simp [escapeEntry,quoteRun,quote,acceptedClose]
  · have h : (0 : Nat) ≠ n := by omega
    simp [escapeEntry,quoteRun,quote,acceptedClose,h]

#print axioms semantic_single_normal_quote_kept
#print axioms semantic_adjacent_normal_quotes_consume_one
#print axioms semantic_exact_heredoc_delimiter_kept
#print axioms semantic_mismatched_heredoc_target_is_one_quote
#print axioms opaque_frame_differs_at_retained_normal_close
#print axioms semantic_unicode_prefix_precedes_simple
#print axioms semantic_simple_cr_leaves_lf_separate
#print axioms semantic_simple_lf_reports_after_line

end Dots.I137.C667.Quotes
