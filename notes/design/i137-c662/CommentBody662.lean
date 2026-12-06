import Yulang.I137C661Prefix

namespace I137CommentBody662

open I137Prefix661

/-- Extra depth 0 is the one already-open ordinary block comment.
The exhausted case still consumes the entire available body, like the
Rust trivia reader; it does not pretend that a close was observed. -/
inductive BodyEnd where
  | closed (rest : List Char)
  | exhausted (extraDepth : Nat)
  | fuelLimit
  deriving DecidableEq, Repr

/-- Model of the ordinary (unfenced) Rust cursor loop after it has
consumed the initial slash-star. The depth counter and two ascii
markers mirror that loop, and other Unicode scalars are one step. -/
def rustBody : Nat → Nat → List Char → BodyEnd
  | _, d, [] => .exhausted d
  | 0, _, _::_ => .fuelLimit
  | n+1, d, c::rest =>
    if c = '/' ∧ rest.head? = some '*' then rustBody n (d+1) (rest.drop 1)
    else if c = '*' ∧ rest.head? = some '/' then
      match d with
      | 0 => .closed (rest.drop 1)
      | d'+1 => rustBody n d' (rest.drop 1)
    else rustBody n d rest

/-- Instrument the already-published C661 event classifier to stop at
the first return to code; no change to that classifier or checker. -/
def pilotBody : Nat → Nat → List Char → BodyEnd
  | _, d, [] => .exhausted d
  | 0, _, _::_ => .fuelLimit
  | n+1, d, c::cs =>
    let (tag,tail) := readEvent (.block d) c cs
    match tag with
    | .blockOpen => pilotBody n (d+1) tail
    | .blockClose =>
      match d with
      | 0 => .closed tail
      | d'+1 => pilotBody n d' tail
    | _ => pilotBody n d tail

theorem ordinary_body_steps_agree662 (fuel d : Nat) (cs : List Char) :
    pilotBody fuel d cs = rustBody fuel d cs := by
  induction fuel generalizing d cs with
  | zero => cases cs <;> rfl
  | succ n ih =>
    cases cs with
    | nil => rfl
    | cons c rest =>
      by_cases openMarker : c = '/' ∧ rest.head? = some '*'
      · simp [pilotBody,rustBody,readEvent,openMarker,ih]
      · by_cases closeMarker : c = '*' ∧ rest.head? = some '/'
        · cases d <;> simp [pilotBody,rustBody,readEvent,closeMarker,ih]
        · simp [pilotBody,rustBody,readEvent,openMarker,closeMarker,ih]

theorem input_length_is_enough662 (fuel d : Nat) (cs : List Char) (enough : cs.length ≤ fuel) :
    rustBody fuel d cs ≠ .fuelLimit := by
  induction fuel generalizing d cs with
  | zero =>
    have e : cs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero enough)
    simp [e,rustBody]
  | succ n ih =>
    cases cs with
    | nil => simp [rustBody]
    | cons c rest =>
      have len : rest.length ≤ n := by simpa using enough
      have drop : (rest.drop 1).length ≤ n := by rw [List.length_drop]; omega
      by_cases openMarker : c = '/' ∧ rest.head? = some '*'
      · exact (by simpa [rustBody,openMarker] using ih (d+1) (rest.drop 1) drop)
      · by_cases closeMarker : c = '*' ∧ rest.head? = some '/'
        · cases d with
          | zero => simp [rustBody,closeMarker]
          | succ k => simpa [rustBody,openMarker,closeMarker] using ih k (rest.drop 1) drop
        · simpa [rustBody,openMarker,closeMarker] using ih d rest len

/-- The original trivia cursor returns no leftover bytes at EOF even
when the block remains open; the witness records the distinction so it
cannot be passed off as a completed return to code. -/
def leftover : BodyEnd → Option (List Char)
  | .closed rest => some rest
  | .exhausted _ => some []
  | .fuelLimit => none

theorem consumed_suffix_agrees662 (fuel d : Nat) (cs : List Char) :
    leftover (pilotBody fuel d cs) = leftover (rustBody fuel d cs) := by
  rw [ordinary_body_steps_agree662]

theorem eof_is_not_closed662 :
    rustBody 12 0 ("a /* β".toList) = .exhausted 1 ∧
      leftover (rustBody 12 0 ("a /* β".toList)) = some [] := by decide +kernel

theorem closed_inner_and_outer662 :
    rustBody 30 0 ("a /* β */ 日 */tail".toList) = .closed "tail".toList := by decide +kernel

/-- A translated ordinary EOF outcome preserves the pending block and
the earlier bracket stack in the C661 scan; it cannot produce code. -/
theorem exhausted_block_persists662 {fuel d pending : Nat} {cs stack : List Char}
    (finished : rustBody fuel d cs = .exhausted pending) :
    run fuel ⟨.block d,stack⟩ cs = some ⟨.block pending,stack⟩ := by
  induction fuel generalizing d cs with
  | zero =>
    cases cs with
    | nil => cases finished; rfl
    | cons _ _ => contradiction
  | succ n ih =>
    cases cs with
    | nil => cases finished; rfl
    | cons c rest =>
      by_cases opened : c = '/' ∧ rest.head? = some '*'
      · have h : rustBody n (d+1) (rest.drop 1) = .exhausted pending := by
          simpa [rustBody,opened] using finished
        simpa [run,readEvent,opened,update] using ih h
      · by_cases closed : c = '*' ∧ rest.head? = some '/'
        · cases d with
          | zero => simp [rustBody,closed] at finished
          | succ d' =>
            have h : rustBody n d' (rest.drop 1) = .exhausted pending := by
              simpa [rustBody,opened,closed] using finished
            simpa [run,readEvent,opened,closed,update] using ih h
        · have h : rustBody n d rest = .exhausted pending := by
            simpa [rustBody,opened,closed] using finished
          simpa [run,readEvent,opened,closed,update] using ih h

/-- For a genuine first closure, C661 resumes its code scanner exactly
at the independently identified retained suffix and with the earlier
stack preserved. This concerns only the comment body transition. -/
theorem closed_block_resumes662 {fuel d : Nat} {cs rest stack : List Char}
    (finished : rustBody fuel d cs = .closed rest) :
    ∃ remaining ≤ fuel, run fuel ⟨.block d,stack⟩ cs = run remaining ⟨.code,stack⟩ rest := by
  induction fuel generalizing d cs with
  | zero => cases cs <;> contradiction
  | succ n ih =>
    cases cs with
    | nil => contradiction
    | cons c remaining =>
      by_cases opened : c = '/' ∧ remaining.head? = some '*'
      · have h : rustBody n (d+1) (remaining.drop 1) = .closed rest := by
          simpa [rustBody,opened] using finished
        obtain ⟨k,le,step⟩ := ih h
        exact ⟨k,Nat.le_trans le (Nat.le_succ _),by simpa [run,readEvent,opened,update] using step⟩
      · by_cases closed : c = '*' ∧ remaining.head? = some '/'
        · cases d with
          | zero =>
            have same : remaining.drop 1 = rest := by simpa [rustBody,closed] using finished
            exact ⟨n,Nat.le_succ _,by simp [run,readEvent,closed,update,same]⟩
          | succ d' =>
            have h : rustBody n d' (remaining.drop 1) = .closed rest := by
              simpa [rustBody,opened,closed] using finished
            obtain ⟨k,le,step⟩ := ih h
            exact ⟨k,Nat.le_trans le (Nat.le_succ _),
              by simpa [run,readEvent,opened,closed,update] using step⟩
        · have h : rustBody n d remaining = .closed rest := by
            simpa [rustBody,opened,closed] using finished
          obtain ⟨k,le,step⟩ := ih h
          exact ⟨k,Nat.le_trans le (Nat.le_succ _),
            by simpa [run,readEvent,opened,closed,update] using step⟩

#print axioms ordinary_body_steps_agree662
#print axioms input_length_is_enough662
#print axioms consumed_suffix_agrees662
#print axioms eof_is_not_closed662
#print axioms closed_inner_and_outer662
#print axioms exhausted_block_persists662
#print axioms closed_block_resumes662

end I137CommentBody662
