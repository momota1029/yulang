import Yulang.I137C661Prefix

namespace I137NormalString663

open I137Prefix661

/-- Excluding CR and LF is our restriction, not a Rust rejection rule. -/
def textChar (c : Char) : Bool :=
  !(c == '"' || c == '\\' || c == '%' || c == '\r' || c == '\n')

def oneEscape (c : Char) (suffix : List Char) : Bool :=
  !(c == '"' || c == '\r' || c == '\n' || (c == 'u' && suffix.head? == some '{'))

/-- Cursor model after the normal opener in unfenced ordinary text.
Interpolation, multiline and unicode escape subgrammars are outside it.
The lone quote immediately after a backslash is left for the close
and gets a Missing. EOF is not reported as a successful close either. -/
inductive End where
  | closed (rest : List Char)
  | missingTargetBeforeClose (rest : List Char)
  | missingEOF | outside | fuelLimit
  deriving DecidableEq, Repr

def read : Nat → List Char → End
  | _, [] => .missingEOF
  | 0, _::_ => .fuelLimit
  | n+1, c::cs =>
    if c = '"' then .closed cs
    else if c = '\\' then
      match cs with
      | [] => .missingEOF
      | x::rest =>
        if x = '"' then
          if rest.head? = some '"' then
            if n = 0 then .fuelLimit else .closed (rest.drop 1)
          else .missingTargetBeforeClose rest
        else if oneEscape x rest then read n rest else .outside
    else if textChar c then read n cs else .outside

/-- Independent spelling judgment: the escaped-quote rule has two quotes. -/
inductive Written : List Char → List Char → Prop where
  | close (rest) : Written ('"'::rest) rest
  | text {c cs tail} : textChar c = true → Written cs tail → Written (c::cs) tail
  | escape {x cs tail} :
      oneEscape x cs = true → Written cs tail → Written ('\\'::x::cs) tail
  | quoteThenClose (tail) : Written ('\\'::'"'::'"'::tail) tail

private theorem text_not {c} (h : textChar c = true) :
    c ≠ '"' ∧ c ≠ '\\' ∧ c ≠ '%' ∧ c ≠ '\r' ∧ c ≠ '\n' := by
  simpa [textChar,and_assoc] using h

private theorem escape_not {c xs} (h : oneEscape c xs = true) :
    c ≠ '"' ∧ c ≠ '\r' ∧ c ≠ '\n' := by
  simp only [oneEscape,Bool.not_eq_true',Bool.or_eq_false_iff,beq_eq_false_iff_ne] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2⟩

theorem read_sound {fuel xs tail} (h : read fuel xs = .closed tail) : Written xs tail := by
  induction fuel generalizing xs with
  | zero => cases xs <;> contradiction
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons c cs =>
      by_cases quote : c = '"'
      · subst c
        have eq : cs = tail := by simpa [read] using h
        subst tail
        exact .close _
      · by_cases slash : c = '\\'
        · subst c
          cases cs with
          | nil => contradiction
          | cons x rest =>
            by_cases quoteX : x = '"'
            · subst x
              cases rest with
              | nil => contradiction
              | cons y ys =>
                by_cases second : y = '"'
                · subst y
                  cases n with
                  | zero => contradiction
                  | succ m =>
                    have eq : ys = tail := by simpa [read] using h
                    subst tail
                    exact .quoteThenClose _
                · simp [read,second] at h
            · by_cases l : oneEscape x rest = true
              · exact .escape l (ih (by simpa [read,quoteX,l] using h))
              · simp [read,quoteX,l] at h
        · by_cases t : textChar c = true
          · exact .text t (ih (by simpa [read,quote,slash,t] using h))
          · simp [read,quote,slash,t] at h

theorem read_complete {xs tail} (h : Written xs tail) (fuel : Nat)
    (size : xs.length ≤ fuel) : read fuel xs = .closed tail := by
  induction h generalizing fuel with
  | close tail =>
    cases fuel with
    | zero => simp at size
    | succ n => rfl
  | @text c cs tail hc step ih =>
    cases fuel with
    | zero => simp at size
    | succ k =>
      have le : cs.length ≤ k := by simpa using size
      have hh := text_not hc
      simpa [read,hh.1,hh.2.1,hc] using ih k le
  | @escape x cs tail hx step ih =>
    cases fuel with
    | zero => simp at size
    | succ k =>
      have le : cs.length ≤ k := by simp at size; omega
      simpa [read,(escape_not hx).1,hx] using ih k le
  | quoteThenClose tail =>
    cases fuel with
    | zero => simp at size
    | succ k =>
      cases k with
      | zero => simp at size
      | succ k => rfl

theorem write_read_iff (xs tail : List Char) :
    read xs.length xs = .closed tail ↔ Written xs tail :=
  ⟨read_sound, fun h => read_complete h _ (Nat.le_refl _)⟩

/-- A scoped Rust-model successful body also makes the older prefix
machine resume in code at the exact suffix with the same stack.
The reverse is false: the prefix machine ignores those escape checks. -/
theorem old_run_resumes_on_written {xs tail : List Char} (h : Written xs tail)
    (fuel : Nat) (size : xs.length ≤ fuel) (stack : List Char) :
    ∃ remaining ≤ fuel, run fuel ⟨.quoted,stack⟩ xs = run remaining ⟨.code,stack⟩ tail := by
  induction h generalizing fuel with
  | close tail =>
    cases fuel with
    | zero => simp at size
    | succ n => exact ⟨n,Nat.le_succ _,by simp [run,readEvent,update]⟩
  | @text c cs tail hc next ih =>
    cases fuel with
    | zero => simp at size
    | succ n =>
      have le : cs.length ≤ n := by simpa using size
      obtain ⟨k,hk,eq⟩ := ih n le
      obtain ⟨a,b,d,e,f⟩ := text_not hc
      exact ⟨k,Nat.le_trans hk (Nat.le_succ _),by
        simpa [run,readEvent,update,a,b,d,e,f] using eq⟩
  | @escape x cs tail hx next ih =>
    cases fuel with
    | zero => simp at size
    | succ k =>
      cases k with
      | zero => simp at size
      | succ n =>
        have le : cs.length ≤ n := by simpa using size
        obtain ⟨k,hk,eq⟩ := ih n le
        obtain ⟨_,cr,lf⟩ := escape_not hx
        exact ⟨k,by omega,by simpa [run,readEvent,update,cr,lf] using eq⟩
  | quoteThenClose tail =>
    cases fuel with
    | zero => simp at size
    | succ x =>
      cases x with
      | zero => simp at size
      | succ y =>
        cases y with
        | zero => simp at size
        | succ n => exact ⟨n,by omega,by simp [run,readEvent,update]⟩

/-- The old machine closes at the last quote. The pinned Rust branch
instead marks a missing escape target, closes at the first quote and
returns x + quote. This is not a counterexample to the old frozen Prop. -/
theorem escape_projection_not_reversible :
    run 4 ⟨.quoted,[]⟩ ['\\','"','x','"'] = some initial ∧
    read 4 ['\\','"','x','"'] = .missingTargetBeforeClose ['x','"'] := by decide +kernel

theorem escaped_quote_at_end_has_no_recovery :
    read 7 ['日','\\','"','"','a','b','c'] = .closed ['a','b','c'] := by decide +kernel

theorem ordinary_special_chars_are_outside :
    read 6 ['%','{','x','}','"'] = .outside ∧
    read 6 ['\\','u','{','1','}','"'] = .outside ∧
    read 3 ['日','\n','"'] = .outside := by decide +kernel

end I137NormalString663
