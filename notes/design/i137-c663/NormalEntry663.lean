import Yulang.I137C663Prefix

namespace NormalEntry663

open I137Prefix661 I137Prefix663 I137NormalString663

inductive Opener where
  | normal | heredoc (width : Nat)
  deriving DecidableEq, Repr

/-- The pinned ordinary lexical quote-run count starts at the opening
quote. Runs of length one and two both consume one byte and select the
normal body; width three or greater selects a heredoc and consumes all
opener quotes. Body and close remain separate. -/
def opener : List Char → Option (Opener × List Char)
  | '"'::cs =>
    if cs.take 2 = ['"','"'] then
      some (.heredoc (1 + (cs.takeWhile (· == '"')).length),cs.dropWhile (· == '"'))
    else some (.normal,cs)
  | _ => none

theorem no_triple_enters_quoted_mode (cs : List Char) (stack : List Char) :
    opener ('"'::cs) = some (.normal,cs) ↔
      readEvent .code '"' cs = (.quote,cs) ∧
      update ⟨.code,stack⟩ .quote = some ⟨.quoted,stack⟩ := by
  by_cases triple : cs.take 2 = ['"','"']
  · simp [opener, readEvent,triple]
  · simp [opener,readEvent,triple,update]

theorem empty_string_not_heredoc (tail : List Char) (notThree : tail.head? ≠ some '"') :
    opener ('"'::'"'::tail) = some (.normal,'"'::tail) ∧
      I137NormalString663.read (tail.length + 1) ('"'::tail) = .closed tail := by
  constructor
  · cases tail with
    | nil => rfl
    | cons c cs =>
      have no : c ≠ '"' := by simpa using notThree
      simp [opener,no]
  · rfl

theorem triple_quotes_outside_ordinary_scope (tail : List Char) :
    (∃ n rest, opener ('"'::'"'::'"'::tail) = some (.heredoc n,rest) ∧ 3 ≤ n) ∧
      readEvent .code '"' ('"'::'"'::tail) = (.outOfScope,'"'::'"'::tail) := by
  refine ⟨⟨1 + (('"'::'"'::tail).takeWhile (· == '"')).length, tail.dropWhile (· == '"'),
    ?_,?_⟩,rfl⟩
  · simp [opener]
  · simp <;> omega

/-- From the initial opener through the same-line body, the scoped pass
must use the corresponding first normal close and exact leftover
characters. This is not a claim about heredoc or a fragment that
begins inside a fence. -/
theorem first_normal_close_from_code (cs : List Char) (stack : List Char)
    (result : State) (fuel : Nat)
    (normal : opener ('"'::cs) = some (.normal,cs))
    (h : readScoped (fuel+1) ⟨.code,stack⟩ ('"'::cs) = some result)
    (notQuoted : result.mode ≠ .quoted) (notEscape : result.mode ≠ .escaped) :
    ∃ tail remaining,
      I137NormalString663.read cs.length cs = .closed tail ∧
      readScoped remaining ⟨.code,stack⟩ tail = some result := by
  have ⟨mark,enter⟩ := (no_triple_enters_quoted_mode cs stack).mp normal
  have ready : readScoped fuel ⟨.quoted,stack⟩ cs = some result := by
    simpa [readScoped,admitted,mark,enter] using h
  obtain ⟨tail,remaining,bytes,close⟩ := scoped_quote_reaches_first_close ready notQuoted notEscape
  exact ⟨tail,remaining,(write_read_iff _ _).mpr bytes,close⟩

end NormalEntry663

#print axioms NormalEntry663.no_triple_enters_quoted_mode
#print axioms NormalEntry663.empty_string_not_heredoc
#print axioms NormalEntry663.triple_quotes_outside_ordinary_scope
#print axioms NormalEntry663.first_normal_close_from_code
