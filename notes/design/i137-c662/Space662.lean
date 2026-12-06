import Status662

namespace I137Terminal661

/-- A raw character splicing trace. Only horizontal gap runs may grow;
the first character of every gap is retained. The inserted padding is
parameterized independently at every gap. This is a lexical experiment,
not a claim that every real Rust layout interprets tabs identically. -/
inductive Widened662 : List Char → List Char → List Token → Prop
  | empty : Widened662 [] [] []
  | word {c name left right ts} : nameHead c = true →
      Maximal nameTail name left → Widened662 left right ts →
      Widened662 (c :: (name ++ left)) (c :: (name ++ right))
        (.word (String.ofList (c::name)) :: ts)
  | gap {c gap pad left right ts} : horizontal c = true →
      Maximal horizontal gap left → pad.all horizontal = true →
      Widened662 left right ts →
      Widened662 (c :: (gap ++ left)) (c :: ((pad ++ gap) ++ right)) (.gap :: ts)
  | path {left right ts} : Widened662 left right ts →
      Widened662 (':'::':'::left) (':'::':'::right) (.path::ts)
  | arrow {left right ts} : Widened662 left right ts →
      Widened662 ('-'::'>'::left) ('-'::'>'::right) (.arrow::ts)
  | literal {chunk left right ts} : chunk.all simpleLiteralChar = true →
      Widened662 left right ts →
      Widened662 ('"' :: (chunk ++ '"'::left)) ('"' :: (chunk ++ '"'::right))
        (.literal (String.ofList chunk)::ts)
  | mark {c left right ts} : Punct c → ¬ (c = ':' ∧ left.head? = some ':') →
      Widened662 left right ts → Widened662 (c::left) (c::right) (.p c :: ts)

private theorem max_transfer {p : Char → Bool} {known old new : List Char}
    (h : Maximal p known old) (heads : old.head? = new.head?) :
    Maximal p known new :=
  ⟨h.1,fun c he => h.2 c (heads.trans he)⟩

private theorem padded_max {p : Char → Bool} {pad known new : List Char}
    (h : Maximal p known new) (ps : pad.all p = true) : Maximal p (pad ++ known) new :=
  ⟨by simp [ps,h.1], h.2⟩

theorem widened_lexical662 {old new : List Char} {ts : List Token}
    (h : Widened662 old new ts) : old.head? = new.head? ∧ Lexed old ts ∧ Lexed new ts := by
  induction h with
  | empty => exact ⟨rfl,.empty,.empty⟩
  | word ch slack _ ih =>
    exact ⟨rfl,.word ch slack ih.2.1,.word ch (max_transfer slack ih.1) ih.2.2⟩
  | gap ch slack pads _ ih =>
    exact ⟨rfl,.gap ch slack ih.2.1,.gap ch (padded_max (max_transfer slack ih.1) pads) ih.2.2⟩
  | path _ ih => exact ⟨rfl,.path ih.2.1,.path ih.2.2⟩
  | arrow _ ih => exact ⟨rfl,.arrow ih.2.1,.arrow ih.2.2⟩
  | literal ok _ ih => exact ⟨rfl,.literal ok ih.2.1,.literal ok ih.2.2⟩
  | mark ok notPath _ ih =>
    have right := fun h' : _ ∧ _ => notPath ⟨h'.1,ih.1.trans h'.2⟩
    exact ⟨rfl,.mark ok notPath ih.2.1,.mark ok right ih.2.2⟩

def gaps662 (ts : List Token) : Nat := ts.count .gap

/-- Uniform padding may have any length and can mix spaces and tabs.
There is no extra length tax from the other tokens or the UTF-8 payload.
This theorem counts *characters*; the raw-window engine separately
works in UTF-8 bytes. -/
theorem pad_all_gaps662 {old : List Char} {ts : List Token} (lx : Lexed old ts)
    (pad : List Char) (sp : pad.all horizontal = true) :
    ∃ widened, Widened662 old widened ts ∧
      widened.length = old.length + pad.length * gaps662 ts := by
  induction lx with
  | empty => exact ⟨[],.empty,by simp [gaps662]⟩
  | @word c nm left ts head tail _ ih =>
    obtain ⟨right,step,len⟩ := ih
    refine ⟨c :: (nm ++ right),.word head tail step,?_⟩
    simp [gaps662,List.length_append,len]
    omega
  | @gap c chunk left ts head tail _ ih =>
    obtain ⟨right,step,len⟩ := ih
    refine ⟨c :: ((pad ++ chunk) ++ right),.gap head tail sp step,?_⟩
    simp [gaps662,List.length_append,len,Nat.mul_add]
    omega
  | @path left ts _ ih =>
    obtain ⟨right,step,len⟩ := ih
    refine ⟨':'::':'::right,.path step,?_⟩
    simp [gaps662,len]
    omega
  | @arrow left ts _ ih =>
    obtain ⟨right,step,len⟩ := ih
    refine ⟨'-'::'>'::right,.arrow step,?_⟩
    simp [gaps662,len]
    omega
  | @literal word left ts good _ ih =>
    obtain ⟨right,step,len⟩ := ih
    refine ⟨'"' :: (word ++ '"'::right),.literal good step,?_⟩
    simp [gaps662,List.length_append,len]
    omega
  | @mark c left ts valid notPath _ ih =>
    obtain ⟨right,step,len⟩ := ih
    refine ⟨c::right,.mark valid notPath step,?_⟩
    simp [gaps662,len]
    omega

theorem open_all_horizontal_gaps662 (s : String) (written : ByteLineWritten s)
    (pad : List Char) (ok : pad.all horizontal = true) :
    ∃ xs ts,
      Widened662 s.toList xs ts ∧ xs.length = s.toList.length + pad.length * gaps662 ts ∧
      ByteLineWritten (String.ofList xs) := by
  obtain ⟨ts,lx,term⟩ := written
  obtain ⟨xs,morph,len⟩ := pad_all_gaps662 lx pad ok
  have newer := (widened_lexical662 morph).2.2
  exact ⟨xs,ts,morph,len,ts,by simpa only [String.toList_ofList] using newer,term⟩

#print axioms widened_lexical662
#print axioms pad_all_gaps662
#print axioms open_all_horizontal_gaps662

end I137Terminal661
