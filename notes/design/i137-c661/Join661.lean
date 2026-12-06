import Yulang.I137C661Prefix

namespace I137Prefix661

private theorem append_nonempty_events (m : Region) (c a b : Char) (xs right : List Char) :
    readEvent m c ((a::b::xs) ++ right) =
      ((readEvent m c (a::b::xs)).1,(readEvent m c (a::b::xs)).2 ++ right) := by
  cases m <;> simp [readEvent,List.take_succ_cons,List.drop_succ_cons]
  all_goals repeat first | rfl | (split <;> simp_all)

/-- Bounded lookahead cannot cross a physical LF seam in this alphabet.
This is deliberately not a concatenation law for arbitrary byte splits. -/
theorem event_append_line (m : Region) (c : Char) (cs tail : List Char)
    (h : (c::cs).getLast? = some '\n') :
    readEvent m c (cs ++ tail) =
      ((readEvent m c cs).1,(readEvent m c cs).2 ++ tail) := by
  cases cs with
  | nil =>
    have hc : c = '\n' := by simpa using h
    subst c
    cases m <;> simp [readEvent]
  | cons a as =>
    cases as with
    | nil =>
      have hc : a = '\n' := by simpa using h
      subst a
      cases m <;> simp [readEvent,List.take_succ_cons]
      all_goals repeat first | rfl | (split <;> simp_all)
    | cons b bs => exact append_nonempty_events m c a b bs tail

private theorem remainder_same_or_tail (m : Region) (c : Char) (cs : List Char) :
    (readEvent m c cs).2 = cs ∨ (readEvent m c cs).2 = cs.drop 1 := by
  cases m <;> simp [readEvent]
  all_goals repeat first | (left; rfl) | (right; rfl) | (split <;> simp_all)

private theorem remainder_ends_line {m c cs e rest} (er : readEvent m c cs = (e,rest))
    (h : (c::cs).getLast? = some '\n') : rest = [] ∨ rest.getLast? = some '\n' := by
  have p := remainder_same_or_tail m c cs
  rw [er] at p
  change rest = cs ∨ rest = cs.drop 1 at p
  rcases p with left | right
  · rw [left]
    cases cs with
    | nil => exact Or.inl rfl
    | cons => exact Or.inr (by simpa using h)
  · rw [right]
    cases cs with
    | nil => exact Or.inl rfl
    | cons a as =>
      cases as with
      | nil => exact Or.inl rfl
      | cons => exact Or.inr (by simpa using h)

theorem reads_append_line {s t u : State} {left right : List Char}
    (l : Reads s left t) (w : left = [] ∨ left.getLast? = some '\n')
    (r : Reads t right u) : Reads s (left ++ right) u := by
  induction l with
  | done => exact r
  | @next s v t c cs rest e er h _ ih =>
    have ending : (c::cs).getLast? = some '\n' := by
      rcases w with impossible | ending
      · contradiction
      · exact ending
    have wide := event_append_line s.mode c cs right ending
    rw [er] at wide
    exact .next wide h (ih (remainder_ends_line er ending) r)

#print axioms reads_append_line

end I137Prefix661
