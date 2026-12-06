import Yulang.I137C661Terminal
import WordDispatch663

namespace WordSeam664

open I137Terminal661

/-- The ASCII slice of the pinned source-identifier reader: after a
maximal identifier body, it consumes at most one question mark or
bang. This scope does not model the complete Rust XID tables. -/
def isQBang (c : Char) : Bool := c == '?' || c == '!'

def withSuffix (base rest : List Char) : List Char × List Char :=
  match rest with
  | [] => (base,[])
  | c::cs => if isQBang c then (base ++ [c],cs) else (base,rest)

def readWord : List Char → Option (List Char × List Char)
  | [] => none
  | c::cs =>
    if nameHead c || c == '_' then
      some (withSuffix (c::cs.takeWhile nameTail) (cs.dropWhile nameTail))
    else none

def WrittenWord (xs word rest : List Char) : Prop :=
  ∃ c chunk tail,
    (nameHead c || c == '_') = true ∧
    chunk.all nameTail = true ∧
    (∀ next, tail.head? = some next → nameTail next = false) ∧
    xs = c :: chunk ++ tail ∧
    ((word = c::chunk ∧ rest = tail ∧
       ∀ next, tail.head? = some next → isQBang next = false) ∨
     ∃ mark, isQBang mark = true ∧ tail = mark::rest ∧ word = c::chunk ++ [mark])

private theorem split_while {p : Char → Bool} {cs tail : List Char}
    (h : cs.all p = true) (stop : ∀ c, tail.head? = some c → p c = false) :
    (cs ++ tail).takeWhile p = cs ∧ (cs ++ tail).dropWhile p = tail := by
  induction cs with
  | nil =>
    cases tail with
    | nil => exact ⟨rfl,rfl⟩
    | cons c cs => simp [stop c rfl]
  | cons c cs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have e := ih h.2
    simp [h.1,e.1,e.2]

private theorem stopped {xs : List Char} {p : Char → Bool} {c : Char}
    (h : (xs.dropWhile p).head? = some c) : p c = false := by
  induction xs with
  | nil => contradiction
  | cons a as ih =>
    by_cases k : p a = true
    · exact ih (by simpa [List.dropWhile_cons,k] using h)
    · have pos : a = c := by simpa [List.dropWhile_cons,k] using h
      subst c
      simpa using k

theorem exact_ascii_word {xs word rest : List Char} :
    readWord xs = some (word,rest) ↔ WrittenWord xs word rest := by
  constructor
  · intro r
    cases xs with
    | nil => contradiction
    | cons c cs =>
      by_cases head : (nameHead c || c == '_') = true
      · simp only [readWord,head,ite_true] at r
        let front := cs.takeWhile nameTail
        let tail := cs.dropWhile nameTail
        change some (withSuffix (c::front) tail) = some (word,rest) at r
        have whole : c::cs = c::front ++ tail := by
          simp only [List.cons_append,front,tail,List.takeWhile_append_dropWhile]
        refine ⟨c,front,tail,head,List.all_takeWhile,fun x h => stopped h,whole,?_⟩
        cases h : tail with
        | nil =>
          have pair : (c::front,([] : List Char)) = (word,rest) := by
            simpa only [withSuffix,h] using Option.some.inj r
          have eq := Prod.mk.inj pair
          exact Or.inl ⟨eq.1.symm,eq.2.symm,by simp⟩
        | cons m ms =>
          by_cases good : isQBang m = true
          · have eq := Prod.mk.inj (Option.some.inj (by simpa [withSuffix,h,good] using r))
            exact Or.inr ⟨m,good,by rw [eq.2],eq.1.symm⟩
          · have eq := Prod.mk.inj (Option.some.inj (by simpa [withSuffix,h,good] using r))
            refine Or.inl ⟨eq.1.symm,eq.2.symm,?_⟩
            intro x e
            simp only [List.head?_cons,Option.some.injEq] at e
            subst x
            simpa using good
      · simp [readWord,head] at r
  · rintro ⟨c,chunk,tail,head,body,stop,rfl,bare | extra⟩
    · obtain ⟨rfl,rfl,safe⟩ := bare
      simp only [List.cons_append,readWord,head,ite_true]
      obtain ⟨lhs,rhs⟩ := split_while body stop
      rw [lhs,rhs]
      cases rest with
      | nil => rfl
      | cons d ds => simp [withSuffix,safe d rfl]
    · obtain ⟨mark,yes,rfl,rfl⟩ := extra
      simp only [List.cons_append,readWord,head,ite_true]
      obtain ⟨lhs,rhs⟩ := split_while body stop
      rw [lhs,rhs]
      simp [withSuffix,yes]

theorem single_attached_suffix_not_bare_if :
    readWord "if?!".toList = some ("if?".toList,"!".toList) ∧
      WordDispatch663.nudKeyword "if?" = false ∧
      WordDispatch663.nudKeyword "if" = true := by decide +kernel

theorem a_horizontal_gap_stops_before_suffix :
    readWord "if ?".toList = some ("if".toList," ?".toList) := by decide +kernel

end WordSeam664

#print axioms WordSeam664.exact_ascii_word
#print axioms WordSeam664.single_attached_suffix_not_bare_if
#print axioms WordSeam664.a_horizontal_gap_stops_before_suffix
