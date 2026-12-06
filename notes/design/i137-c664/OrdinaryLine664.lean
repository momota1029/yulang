import Yulang.I137C663Prefix

namespace OrdinaryLine664

open I137Prefix661 I137Prefix663

def isBreak (c : Char) : Bool := c == '\r' || c == '\n'

/-- Translation of the pinned unfenced ordinary comment body loop:
after slash-slash, consume all characters until the first CR or LF,
leaving the terminator for the ordinary newline path. -/
def splitBody (body : List Char) : List Char × List Char :=
  (body.takeWhile (fun c => !isBreak c), body.dropWhile (fun c => !isBreak c))

theorem pieces_conserve_source (body : List Char) :
    (splitBody body).1 ++ (splitBody body).2 = body := by
  exact List.takeWhile_append_dropWhile

private theorem line_plain {c : Char} {xs stack : List Char} {fuel : Nat}
    (h : isBreak c = false) :
    readScoped (fuel+1) ⟨.line,stack⟩ (c::xs) =
      readScoped fuel ⟨.line,stack⟩ xs := by
  have no : ¬ (c = '\r' ∨ c = '\n') := by simpa [isBreak,not_or] using h
  simp [readScoped,admitted,readEvent,update,no]

private theorem line_break {c : Char} {xs stack : List Char} {fuel : Nat}
    (h : isBreak c = true) :
    readScoped (fuel+1) ⟨.line,stack⟩ (c::xs) =
      readScoped fuel ⟨.code,stack⟩ xs := by
  have yes : c = '\r' ∨ c = '\n' := by simpa [isBreak] using h
  simp [readScoped,admitted,readEvent,update,yes]

/-- If the original slash-comment body is followed by CR/LF, the
Lean source scanner reaches its exact same pre-break suffix, consumes
one scalar with the ordinary end-line transition, and then resumes
with the previous delimiter stack. No body character can close it. -/
theorem resumption_after_line_body (body : List Char) (c : Char) (tail stack : List Char)
    (clean : body.all (fun ch => !isBreak ch) = true) (brk : isBreak c = true)
    (fuel : Nat) :
    splitBody (body ++ c::tail) = (body,c::tail) ∧
    readScoped (body.length + 1 + fuel) ⟨.line,stack⟩ (body ++ c::tail) =
      readScoped fuel ⟨.code,stack⟩ tail := by
  induction body with
  | nil =>
    refine ⟨by simp [splitBody,brk],?_⟩
    simpa [Nat.add_comm 1 fuel] using
      line_break (c := c) (xs := tail) (stack := stack) (fuel := fuel) brk
  | cons d ds ih =>
    simp only [List.all_cons,Bool.and_eq_true,Bool.not_eq_true'] at clean
    obtain ⟨notbrk,h⟩ := clean
    have hh := ih (by simpa only [Bool.not_eq_true'] using h)
    have left := congrArg Prod.fst hh.1
    have right := congrArg Prod.snd hh.1
    refine ⟨?_,?_⟩
    · simp only [splitBody] at left right
      simp [splitBody,notbrk,left,right]
    · rw [show (d::ds).length + 1 + fuel = ds.length + 1 + fuel + 1 by simp; omega]
      change readScoped ((ds.length+1+fuel)+1) ⟨.line,stack⟩ (d::(ds ++ c::tail)) =
        readScoped fuel ⟨.code,stack⟩ tail
      rw [line_plain notbrk]
      exact hh.2

theorem eof_line_body_stays_opaque (body stack : List Char)
    (clean : body.all (fun c => !isBreak c) = true) (fuel : Nat) :
    splitBody body = (body,[]) ∧
      readScoped (body.length + fuel) ⟨.line,stack⟩ body = some ⟨.line,stack⟩ := by
  induction body with
  | nil => cases fuel <;> exact ⟨rfl,rfl⟩
  | cons d ds ih =>
    simp only [List.all_cons,Bool.and_eq_true,Bool.not_eq_true'] at clean
    obtain ⟨notbrk,h⟩ := clean
    have hh := ih (by simpa only [Bool.not_eq_true'] using h)
    have left := congrArg Prod.fst hh.1
    have right := congrArg Prod.snd hh.1
    refine ⟨?_,?_⟩
    · simp only [splitBody] at left right
      simp [splitBody,notbrk,left,right]
    · change readScoped ((ds.length+1)+fuel) ⟨.line,stack⟩ (d::ds) = _
      rw [show ds.length + 1 + fuel = ds.length + fuel + 1 by omega,line_plain notbrk]
      exact hh.2

/-- A real slash-slash opener takes two source scalars as one event.
With preserved stack, the body and trailing break consume exactly
the budget of one opener, the body characters and one break. -/
theorem slash_open_and_restart (body : List Char) (c : Char) (tail stack : List Char)
    (clean : body.all (fun ch => !isBreak ch) = true) (brk : isBreak c = true)
    (fuel : Nat) :
    readScoped (body.length + 1 + fuel + 1) ⟨.code,stack⟩
      ('/'::'/'::(body ++ c::tail)) = readScoped fuel ⟨.code,stack⟩ tail := by
  simpa [readScoped,admitted,readEvent,update] using
    (resumption_after_line_body body c tail stack clean brk fuel).2

theorem newline_cursor_before_crlf :
    splitBody "日 /* quote \" */\r\nmy next = true".toList =
      ("日 /* quote \" */".toList, "\r\nmy next = true".toList) := by decide +kernel

end OrdinaryLine664

#print axioms OrdinaryLine664.pieces_conserve_source
#print axioms OrdinaryLine664.resumption_after_line_body
#print axioms OrdinaryLine664.eof_line_body_stays_opaque
#print axioms OrdinaryLine664.slash_open_and_restart
#print axioms OrdinaryLine664.newline_cursor_before_crlf
